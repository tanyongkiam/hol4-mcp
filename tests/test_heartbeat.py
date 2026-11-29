"""Long calls send progress notifications while they run: each resets the
client's idle timeout and says what the call is doing. None follows the
reply, and none names a request the client has cancelled."""
import asyncio
import time
from types import SimpleNamespace

from hol4_mcp import budgets
from hol4_mcp import hol_mcp_server as srv

SCRIPT = """\
Theory beat

Theorem slow:
  T
Proof
  (fn g => (OS.Process.sleep (Time.fromSeconds 3); ALL_TAC g)) >> simp[]
QED

Theorem target:
  T /\\ T
Proof
  conj_tac >> simp[]
QED
"""


def _line(text, needle):
    return next(i for i, ln in enumerate(text.split("\n"), 1) if needle in ln)


async def test_a_navigation_reports_progress_through_the_mcp_protocol(tmp_path, monkeypatch):
    from fastmcp import Client
    monkeypatch.setattr(budgets, "PROGRESS_INTERVAL", 0.5)
    script = tmp_path / "beatScript.sml"
    script.write_text(SCRIPT)
    reports = []

    async def collect(progress, total, message):
        reports.append((progress, message))

    session = "heartbeat_nav"
    try:
        async with Client(srv.mcp) as client:
            result = await client.call_tool("hol_state_at", {
                "file": str(script), "line": _line(SCRIPT, "conj_tac"), "col": 3,
                "session": session}, progress_handler=collect)
        assert "=== Goal" in result.content[0].text, result
        assert len(reports) >= 2, reports
        progress = [p for p, _ in reports]
        assert progress == sorted(progress) and len(set(progress)) == len(progress), reports
        assert all(m.startswith("hol_state_at: ") for _, m in reports), reports
        assert any("preceding theorem slow" in m for _, m in reports), reports
    finally:
        await srv.hol_stop(session=session)


class _Request:
    """A stand-in MCP request: its token, and whether the client still awaits it."""

    def __init__(self):
        self.request_id = 7
        self.meta = SimpleNamespace(progressToken="token")
        self.session = SimpleNamespace(_in_flight={7: SimpleNamespace(_completed=False)})


class _Context:
    def __init__(self):
        self.request_context = _Request()
        self.sent = []

    async def report_progress(self, progress, total=None, message=None):
        self.sent.append((time.monotonic(), progress, message))


def _fake_request(monkeypatch, interval=0.05):
    context = _Context()
    monkeypatch.setattr(srv, "get_context", lambda: context)
    monkeypatch.setattr(budgets, "PROGRESS_INTERVAL", interval)
    return context


async def test_no_notification_follows_the_reply(monkeypatch):
    context = _fake_request(monkeypatch)

    @srv._heartbeat()
    async def tool(session: str = "default"):
        await asyncio.sleep(0.3)
        return "done"

    assert await tool() == "done"
    replied = time.monotonic()
    count = len(context.sent)
    assert count >= 3, context.sent
    await asyncio.sleep(0.2)
    assert len(context.sent) == count and all(t <= replied for t, _, _ in context.sent)


async def test_a_retired_request_gets_no_notification(monkeypatch):
    context = _fake_request(monkeypatch)
    responder = context.request_context.session._in_flight[7]

    @srv._heartbeat()
    async def tool(session: str = "default"):
        await asyncio.sleep(0.2)
        responder._completed = True     # the client cancelled the request
        retired = time.monotonic()
        await asyncio.sleep(0.3)
        return retired

    retired = await tool()
    assert context.sent and all(t < retired for t, _, _ in context.sent), context.sent


async def test_a_cancelled_call_is_silent_through_its_recovery(monkeypatch):
    """A guarded call's recovery runs shielded after the cancel: it sends nothing."""
    context = _fake_request(monkeypatch)
    recovering = asyncio.Event()
    began = []

    async def slow_recovery(key, intent=None):
        began.append(time.monotonic())
        recovering.set()
        await asyncio.sleep(0.4)
        return "recovered"

    monkeypatch.setattr(srv, "_recover_cancelled_operation", slow_recovery)

    @srv._heartbeat(srv._session_activity())
    @srv._serialized_session()
    async def tool(session: str = "heartbeat_cancel"):
        await asyncio.sleep(10)

    call = asyncio.create_task(tool())
    await asyncio.sleep(0.2)
    call.cancel()
    await recovering.wait()
    try:
        await call
    except asyncio.CancelledError:
        pass
    assert context.sent and all(t < began[0] for t, _, _ in context.sent), context.sent


async def test_a_waiting_call_names_the_holder(monkeypatch):
    context = _fake_request(monkeypatch)
    release = asyncio.Event()

    @srv._serialized_session()
    async def holder(session: str = "heartbeat_wait"):
        await release.wait()

    @srv._heartbeat(srv._session_activity())
    @srv._serialized_session()
    async def waiter(session: str = "heartbeat_wait"):
        return "ran"

    held = asyncio.create_task(holder())
    await asyncio.sleep(0.05)
    waiting = asyncio.create_task(waiter())
    await asyncio.sleep(0.2)
    release.set()
    assert await waiting == "ran"
    await held
    assert any("waiting for session 'heartbeat_wait', held by holder" in m
               for _, _, m in context.sent), context.sent


async def test_a_tool_called_by_another_reports_through_its_caller(monkeypatch):
    """Auto-init calls hol_start inside hol_state_at: one token, one sequence."""
    context = _fake_request(monkeypatch)

    @srv._heartbeat()
    async def inner(session: str = "default"):
        await asyncio.sleep(0.3)

    @srv._heartbeat()
    async def outer(session: str = "default"):
        await inner()
        await asyncio.sleep(0.1)

    await outer()
    progress = [p for _, p, _ in context.sent]
    assert progress == sorted(progress) and len(set(progress)) == len(progress), context.sent
    assert all(m.startswith("outer: ") for _, _, m in context.sent), context.sent


async def test_a_tool_a_job_calls_reports_through_the_awaiting_call(monkeypatch):
    """A navigation runs as a job, a task of its own: auto-init's hol_start
    inside it still reports through the call that awaits the job."""
    context = _fake_request(monkeypatch)

    @srv._heartbeat()
    async def inner(session: str = "default"):
        await asyncio.sleep(0.3)

    @srv._heartbeat(srv._session_activity())
    @srv._session_job
    async def outer(session: str = "heartbeat_job", wait: float = None,
                    suspect_after: float = None):
        await inner()
        await asyncio.sleep(0.1)
        return "done"

    assert await outer() == "done"
    progress = [p for _, p, _ in context.sent]
    assert progress == sorted(progress) and len(set(progress)) == len(progress), context.sent
    assert context.sent and all(m.startswith("outer: ") for _, _, m in context.sent), context.sent


async def test_a_momentary_internal_cancel_count_does_not_stop_it(monkeypatch):
    """A call's own timeouts raise its task's cancel count while it runs."""
    context = _fake_request(monkeypatch)

    @srv._heartbeat()
    async def tool(session: str = "default"):
        deadline = time.monotonic() + 0.4
        while time.monotonic() < deadline:
            try:
                async with asyncio.timeout(0.001):
                    await asyncio.sleep(1)
            except TimeoutError:
                pass
        return "done"

    assert await tool() == "done"
    assert len(context.sent) >= 4, context.sent


async def test_no_token_or_no_interval_sends_nothing(monkeypatch):
    context = _fake_request(monkeypatch, interval=0)

    @srv._heartbeat()
    async def tool(session: str = "default"):
        await asyncio.sleep(0.2)
        return "done"

    assert await tool() == "done" and context.sent == []
    monkeypatch.setattr(budgets, "PROGRESS_INTERVAL", 0.05)
    context.request_context.meta = None
    assert await tool() == "done" and context.sent == []


async def test_a_build_wait_is_not_capped_at_100_seconds(monkeypatch):
    """hol_build_status(wait=) blocks until the job ends, however long."""
    waited = {}

    class _Done:
        def is_set(self):
            return False

        async def wait(self):
            await asyncio.sleep(3600)

    async def wait_for(awaitable, timeout):
        waited["timeout"] = timeout
        awaitable.close()
        raise asyncio.TimeoutError

    job = SimpleNamespace(proc=SimpleNamespace(returncode=None), done=_Done(),
                          cancel_requested=False, finished=None, started=time.time(),
                          log=srv.Path("/nonexistent"), workdir="w", target="t",
                          claim=None, trace_note="")
    monkeypatch.setitem(srv._build_jobs, "jobX", job)
    monkeypatch.setattr(srv.asyncio, "wait_for", wait_for)
    await srv.hol_build_status("jobX", wait=5000, tail=0)
    assert waited["timeout"] == 5000
