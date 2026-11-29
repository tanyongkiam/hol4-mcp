"""A navigation or check whose current step runs past `suspect_after` returns
STILL RUNNING while the step keeps running as a job. The same call with
wait= returns the job's result without re-running it; a call after an edit
replaces the job; any other call is refused while the file is unchanged.
Startup, dependency loads and unedited prefix items never count, so a cold
start runs to its target in one call."""
import asyncio
import re
import time
from types import SimpleNamespace

import anyio
import pytest

from hol4_mcp import budgets
from hol4_mcp import hol_mcp_server as srv
from hol4_mcp.hol_session import HOLSession


def _sleep_tac(seconds: int, log=None) -> str:
    """A tactic that sleeps `seconds` (a stand-in for a loop when long), first
    appending a line to `log` so a test can count its runs."""
    note = (f'let val f = TextIO.openAppend "{log}" in TextIO.output (f, "ran\\n"); '
            f'TextIO.closeOut f end; ' if log else "")
    return f"(fn g => ({note}OS.Process.sleep (Time.fromSeconds {seconds}); ALL_TAC g))"


def _script(target_tac: str, pre_tac: str = "simp[]") -> str:
    return f"""\
Theory softret

Theorem pre:
  T
Proof
  {pre_tac}
QED

Theorem target:
  T
Proof
  ALL_TAC >>
  {target_tac} >>
  simp[]
QED
"""


def _line(text, needle, nth=1):
    hits = [i for i, ln in enumerate(text.split("\n"), 1) if needle in ln]
    return hits[nth - 1]


def _runs(log) -> int:
    return log.read_text().count("ran") if log.exists() else 0


def _write(tmp_path, text):
    script = tmp_path / "softretScript.sml"
    script.write_text(text)
    return script


async def _warm(script, session):
    """Start the session and load `pre`, so a later call's time is the target's."""
    text = script.read_text()
    state = await srv.hol_state_at(line=_line(text, "ALL_TAC >>"), file=str(script),
                                   session=session)
    assert "=== Goal" in state, state


async def test_a_looping_target_step_returns_still_running_naming_it(tmp_path):
    text = _script(_sleep_tac(600))
    script = _write(tmp_path, text)
    session = "sr_loop"
    try:
        await _warm(script, session)
        started = time.monotonic()
        reply = await srv.hol_state_at(line=_line(text, "QED", 2), session=session,
                                       suspect_after=2)
        took = time.monotonic() - started
        # The plan drops the leading ALL_TAC: the sleep is step 0.
        assert reply.startswith("STILL RUNNING: target step 0 "), reply
        assert f"(line {_line(text, 'OS.Process.sleep')})" in reply, reply
        assert "not a verdict" in reply and "wait=<seconds>" in reply, reply
        assert 2 <= float(re.search(r"has run (\d+)s", reply).group(1)) <= 4, reply
        assert took < 8, took
        assert not srv._jobs[session].task.done()
    finally:
        await srv.hol_stop(session=session)
    assert session not in srv._jobs or srv._jobs[session].task.done()


async def test_wait_returns_the_jobs_result_without_rerunning_it(tmp_path):
    log = tmp_path / "runs.log"
    text = _script(_sleep_tac(6, log))
    script = _write(tmp_path, text)
    session = "sr_attach"
    qed = _line(text, "QED", 2)
    try:
        await _warm(script, session)
        reply = await srv.hol_state_at(line=qed, session=session, suspect_after=2)
        assert reply.startswith("STILL RUNNING"), reply
        assert "hol_state_at(line=" in reply and "wait=<seconds>" in reply, reply
        state = await srv.hol_state_at(line=qed, session=session, suspect_after=2, wait=60)
        assert "No goals (proof complete)" in state, state
        assert _runs(log) == 1, _runs(log)
        assert session not in srv._jobs
    finally:
        await srv.hol_stop(session=session)


async def test_wait_does_not_return_still_running_and_ends_at_its_bound(tmp_path):
    text = _script(_sleep_tac(600))
    script = _write(tmp_path, text)
    session = "sr_bound"
    qed = _line(text, "QED", 2)
    try:
        await _warm(script, session)
        reply = await srv.hol_state_at(line=qed, session=session, suspect_after=1)
        assert reply.startswith("STILL RUNNING"), reply
        started = time.monotonic()
        reply = await srv.hol_state_at(line=qed, session=session, suspect_after=1, wait=4)
        assert time.monotonic() - started < 15
        assert reply.startswith("WAIT EXPIRED: this hol_state_at call's wait= ran out"), reply
        assert "target step 0" in reply and "HOL is back at its prompt" in reply, reply
        assert "val it = 3" in await srv.hol_send("1 + 2;", session=session)
    finally:
        await srv.hol_stop(session=session)


async def test_an_edit_replaces_the_job_and_keeps_the_prefix(tmp_path):
    pre_log = tmp_path / "pre.log"
    text = _script(_sleep_tac(600), pre_tac=_sleep_tac(0, pre_log) + " >> simp[]")
    script = _write(tmp_path, text)
    session = "sr_supersede"
    try:
        await _warm(script, session)
        assert _runs(pre_log) == 1
        reply = await srv.hol_state_at(line=_line(text, "QED", 2), session=session,
                                       suspect_after=1)
        assert reply.startswith("STILL RUNNING"), reply
        old = srv._jobs[session]
        fixed = text.replace(_sleep_tac(600), "ALL_TAC")
        script.write_text(fixed)
        started = time.monotonic()
        state = await srv.hol_state_at(line=_line(fixed, "QED", 2), session=session)
        assert time.monotonic() - started < 30
        assert old.task.done() and old.task.result()[2] == "superseded"
        assert "No goals (proof complete)" in state, state
        assert _runs(pre_log) == 1, "the prefix was replayed again"
        assert "Session reinit" not in state, state
    finally:
        await srv.hol_stop(session=session)


async def test_another_call_on_unchanged_text_is_refused(tmp_path):
    text = _script(_sleep_tac(600))
    script = _write(tmp_path, text)
    session = "sr_refuse"
    qed = _line(text, "QED", 2)
    try:
        await _warm(script, session)
        reply = await srv.hol_state_at(line=qed, session=session, suspect_after=1)
        assert reply.startswith("STILL RUNNING"), reply
        for refused in (
                await srv.hol_state_at(line=_line(text, "ALL_TAC >>"), session=session),
                await srv.hol_send("1 + 2;", session=session),
                await srv.hol_check_proof(theorem="target", session=session),
                await srv.hol_goals(session=session)):
            assert refused.startswith("REFUSED: session 'sr_refuse' is still running"), refused
            assert "wait=<seconds>" in refused and "Nothing was sent" in refused, refused
        job = srv._jobs[session]
        assert not job.task.done()
        reply = await srv.hol_interrupt(session=session)
        assert "detached hol_state_at job" in reply and "no call waits" in reply, reply
        assert job.task.done() and session not in srv._jobs
        assert "val it = 3" in await srv.hol_send("1 + 2;", session=session)
    finally:
        await srv.hol_stop(session=session)


@pytest.mark.parametrize("cancellation", ["task", "scope"])
async def test_cancelling_the_awaiting_call_stops_the_job(tmp_path, cancellation):
    """Esc: the client cancels the call (the MCP server cancels the request's
    scope), and the job, which is the call's work, stops with it."""
    text = _script(_sleep_tac(600))
    script = _write(tmp_path, text)
    session = f"sr_cancel_{cancellation}"
    scopes = []

    async def call():
        navigate = srv.hol_state_at(line=_line(text, "QED", 2), session=session,
                                    suspect_after=0)
        if cancellation != "scope":
            return await navigate
        with anyio.CancelScope() as scope:
            scopes.append(scope)
            return await navigate
        return None     # the scope absorbed its cancel

    try:
        await _warm(script, session)
        task = asyncio.create_task(call())
        await asyncio.sleep(3)
        job = srv._jobs[session]
        assert not task.done() and not job.task.done()
        if cancellation == "scope":
            scopes[0].cancel()
            await task
        else:
            task.cancel()
            with pytest.raises(asyncio.CancelledError):
                await task
        assert job.task.done() and session not in srv._jobs
        assert "val it = 3" in await srv.hol_send("1 + 2;", session=session)
    finally:
        await srv.hol_stop(session=session)


async def test_a_job_no_call_claims_is_interrupted(tmp_path, monkeypatch):
    monkeypatch.setattr(budgets, "ORPHAN_AFTER", 2.0)
    text = _script(_sleep_tac(600))
    script = _write(tmp_path, text)
    session = "sr_orphan"
    try:
        await _warm(script, session)
        reply = await srv.hol_state_at(line=_line(text, "QED", 2), session=session,
                                       suspect_after=1)
        assert reply.startswith("STILL RUNNING") and "after 2s" in reply, reply
        job = srv._jobs[session]
        await asyncio.wait({job.task}, timeout=20)
        assert job.task.done() and session not in srv._jobs
        assert job.task.result()[2] == "orphaned"
        assert "val it = 3" in await srv.hol_send("1 + 2;", session=session)
    finally:
        await srv.hol_stop(session=session)


async def test_a_cold_start_with_a_slow_prefix_runs_to_its_target(tmp_path):
    text = _script("ALL_TAC", pre_tac=_sleep_tac(4) + " >> simp[]")
    script = _write(tmp_path, text)
    session = "sr_cold"
    try:
        state = await srv.hol_state_at(line=_line(text, "QED", 2), file=str(script),
                                       session=session, suspect_after=1)
        assert "No goals (proof complete)" in state, state
        assert "STILL RUNNING" not in state
    finally:
        await srv.hol_stop(session=session)


PREFIX_SCRIPT = """\
Theory softret

Theorem first:
  T
Proof
  simp[]
QED

Theorem pre:
  T
Proof
  {pre_tac} >> simp[]
QED

Theorem target:
  T
Proof
  simp[]
QED
"""


async def test_an_edited_prefix_theorem_counts_and_an_unedited_one_does_not(tmp_path):
    text = PREFIX_SCRIPT.format(pre_tac=_sleep_tac(4))
    script = _write(tmp_path, text)
    session = "sr_prefix"
    target = _line(text, "QED", 3)
    try:
        await srv.hol_state_at(line=target, file=str(script), session=session)
        # An edit to `first` replays `pre`, unedited, for 4s: no STILL RUNNING.
        text = text.replace("simp[]\nQED\n\nTheorem pre", "rw[]\nQED\n\nTheorem pre")
        script.write_text(text)
        started = time.monotonic()
        state = await srv.hol_state_at(line=target, session=session, suspect_after=1)
        assert time.monotonic() - started >= 4, "pre did not replay"
        assert "No goals (proof complete)" in state, state
        # Edited since the session read it, `pre` now runs on: STILL RUNNING.
        text = text.replace(_sleep_tac(4), _sleep_tac(600))
        script.write_text(text)
        reply = await srv.hol_state_at(line=target, session=session, suspect_after=1)
        assert reply.startswith("STILL RUNNING: preceding theorem pre (lines 9-13), "
                                "edited this session"), reply
    finally:
        await srv.hol_stop(session=session)


LOCAL_SCRIPT = """\
Theory softret

local
  val helper = 1
in
Theorem slow_local:
  T
Proof
  {tac} >> simp[]
QED
end

Theorem target:
  T
Proof
  simp[]
QED
"""


async def test_a_local_block_gets_the_per_theorem_budget(tmp_path, monkeypatch):
    from hol4_mcp import hol_cursor
    monkeypatch.setattr(hol_cursor, "PER_THEOREM_TIMEOUT", 3.0)
    text = LOCAL_SCRIPT.format(tac=_sleep_tac(600))
    script = _write(tmp_path, text)
    session = "sr_local"
    try:
        started = time.monotonic()
        reply = await srv.hol_state_at(line=_line(text, "QED", 2), file=str(script),
                                       session=session, timeout=120)
        assert time.monotonic() - started < 60, "the block had the navigation's budget"
        # The span sent with the block: from the header on, through its `end`.
        assert "(local block, lines 1-11): Timeout executing file content" in reply, reply
    finally:
        await srv.hol_stop(session=session)


async def test_a_check_returns_still_running_and_keeps_its_verdict(tmp_path):
    log = tmp_path / "runs.log"
    text = _script(_sleep_tac(5, log))
    script = _write(tmp_path, text)
    session = "sr_check"
    try:
        await _warm(script, session)
        reply = await srv.hol_check_proof(theorem="target", session=session, suspect_after=2)
        # A check numbers its steps from 1, as its trace does.
        assert reply.startswith("STILL RUNNING: target step 1 "), reply
        job = srv._jobs[session]
        await asyncio.wait({job.task}, timeout=30)
        assert job.task.done() and srv._jobs.get(session) is job, "the verdict was not kept"
        verdict = await srv.hol_check_proof(theorem="target", session=session, wait=60)
        assert "Status: OK" in verdict, verdict
        assert _runs(log) == 1, _runs(log)
        assert session not in srv._jobs
    finally:
        await srv.hol_stop(session=session)


async def test_step_marks_arrive_while_the_step_runs_and_a_failure_ends_the_batch(tmp_path):
    from hol4_mcp.hol_session import SCRIPT_DIR
    session = HOLSession(str(tmp_path))
    await session.start()
    try:
        assert "error" not in (await session.send(
            f'use "{SCRIPT_DIR / "sml_helpers" / "tactic_prefix.sml"}";', timeout=60)).lower()
        log = tmp_path / "after.log"
        batch = (
            "val _ = hol4mcp_step_mark (9, 0);\n"
            "val _ = OS.Process.sleep (Time.fromSeconds 2);\n"
            "val _ = hol4mcp_step_mark (9, 1);\n"
            'val _ = raise Fail "step one fails";\n'
            "val _ = hol4mcp_step_mark (9, 2);\n"
            f'val _ = let val f = TextIO.openOut "{log}" in TextIO.closeOut f end;\n')
        reply = asyncio.ensure_future(session.send(batch, timeout=30))
        await asyncio.sleep(1)
        assert [(b, k) for b, k, _ in session.step_marks] == [(9, 0)], session.step_marks
        output = await reply
        assert [(b, k) for b, k, _ in session.step_marks] == [(9, 0), (9, 1)]
        assert session.step_marks[1][2] - session.step_marks[0][2] >= 1.5
        assert "HOL4MCP_STEP" not in output and "step one fails" in output, output
        assert not log.exists(), "a step after the failure ran"
    finally:
        await session.stop()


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


async def test_an_attached_wait_reports_its_step_and_nothing_after_its_reply(
        tmp_path, monkeypatch):
    log = tmp_path / "runs.log"
    text = _script(_sleep_tac(6, log))
    script = _write(tmp_path, text)
    session = "sr_beat"
    qed = _line(text, "QED", 2)
    try:
        await _warm(script, session)
        monkeypatch.setattr(budgets, "PROGRESS_INTERVAL", 0.5)
        first = _Context()
        monkeypatch.setattr(srv, "get_context", lambda: first)
        reply = await srv.hol_state_at(line=qed, session=session, suspect_after=1)
        returned = time.monotonic()
        assert reply.startswith("STILL RUNNING"), reply
        # The job runs on, detached: nothing more is sent for the first call.
        await asyncio.sleep(1.5)
        assert not srv._jobs[session].task.done()
        assert all(sent <= returned for sent, _, _ in first.sent), first.sent
        context = _Context()
        monkeypatch.setattr(srv, "get_context", lambda: context)
        state = await srv.hol_state_at(line=qed, session=session, suspect_after=1, wait=60)
        replied = time.monotonic()
        await asyncio.sleep(1.5)
        assert "No goals (proof complete)" in state, state
        messages = [message for _, _, message in context.sent]
        assert any(m.startswith("hol_state_at: ") and "running target step 0" in m
                   for m in messages), messages
        assert all(sent <= replied for sent, _, _ in context.sent), context.sent
        assert _runs(log) == 1
    finally:
        await srv.hol_stop(session=session)


async def test_still_running_then_wait_through_the_mcp_protocol(tmp_path, monkeypatch):
    from fastmcp import Client
    monkeypatch.setattr(budgets, "PROGRESS_INTERVAL", 0.5)
    log = tmp_path / "runs.log"
    text = _script(_sleep_tac(6, log))
    script = _write(tmp_path, text)
    session = "sr_protocol"
    reports = []

    async def collect(progress, total, message):
        reports.append((progress, message))

    try:
        async with Client(srv.mcp) as client:
            call = {"file": str(script), "line": _line(text, "QED", 2), "session": session,
                    "suspect_after": 2}
            first = await client.call_tool("hol_state_at", call)
            assert first.content[0].text.startswith("STILL RUNNING: target step 0"), first
            # Without file=, which only starts a session: the same request.
            again = {name: value for name, value in call.items() if name != "file"}
            second = await client.call_tool("hol_state_at", {**again, "wait": 60},
                                            progress_handler=collect)
            assert "No goals (proof complete)" in second.content[0].text, second
        assert any("running target step 0" in message for _, message in reports), reports
        assert _runs(log) == 1
    finally:
        await srv.hol_stop(session=session)


async def test_a_file_saved_during_an_attached_wait_is_reported_at_delivery(tmp_path):
    text = _script(_sleep_tac(6))
    script = _write(tmp_path, text)
    session = "sr_saved"
    qed = _line(text, "QED", 2)
    try:
        await _warm(script, session)
        reply = await srv.hol_state_at(line=qed, session=session, suspect_after=2)
        assert reply.startswith("STILL RUNNING"), reply
        waiting = asyncio.create_task(
            srv.hol_state_at(line=qed, session=session, suspect_after=2, wait=60))
        await asyncio.sleep(1)
        assert not waiting.done()
        script.write_text(text.replace("simp[]\nQED\n\nTheorem target", "rw[]\nQED\n\nTheorem target"))
        state = await waiting
        assert "No goals (proof complete)" in state, state
        assert "changed while this call ran" in state, state
    finally:
        await srv.hol_stop(session=session)


async def test_cancelling_a_call_while_its_job_recovers_lets_the_recovery_finish(monkeypatch):
    """Esc while the job recovers from hol_interrupt: a second cancel of the
    job would abort its shielded recovery, so it is waited for."""
    finished = []
    recovering = asyncio.Event()

    async def slow_recovery(key, intent=None):
        recovering.set()
        await asyncio.sleep(0.5)
        finished.append(intent)
        return "recovered"

    monkeypatch.setattr(srv, "_recover_cancelled_operation", slow_recovery)

    @srv._session_job
    async def tool(session: str = "sr_unit_recover", wait: float = None,
                   suspect_after: float = None):
        await asyncio.sleep(30)

    call = asyncio.create_task(tool())
    await asyncio.sleep(0.2)
    interrupt = asyncio.create_task(srv._preempt("sr_unit_recover", "interrupt", wait=10))
    await asyncio.wait_for(recovering.wait(), 10)
    call.cancel()
    with pytest.raises(asyncio.CancelledError):
        await call
    assert finished == ["interrupt"]
    assert await interrupt == "tool"
    assert "sr_unit_recover" not in srv._jobs


async def test_wait_with_no_job_to_wait_for_runs_as_usual_and_says_so():
    @srv._session_job
    async def tool(session: str = "sr_unit_nojob", wait: float = None,
                   suspect_after: float = None):
        await asyncio.sleep(0.2)
        return "the result"

    reply = await tool(wait=0.05)
    # The reply still starts as the call's own does (an ERROR stays first).
    assert reply.startswith("the result\n[wait=: no job of this call was running or kept"), reply


async def test_an_edited_prefix_item_that_finished_counts_from_twice_its_time(tmp_path):
    text = PREFIX_SCRIPT.format(pre_tac="ALL_TAC")
    script = _write(tmp_path, text)
    session = "sr_prefix_cost"
    target = _line(text, "QED", 3)
    try:
        await srv.hol_state_at(line=target, file=str(script), session=session)
        # Edited: `pre` now takes 4s. The first run counts from 1s.
        text = text.replace("ALL_TAC >> simp[]", _sleep_tac(4) + " >> simp[]")
        script.write_text(text)
        reply = await srv.hol_state_at(line=target, session=session, suspect_after=1)
        assert reply.startswith("STILL RUNNING: preceding theorem pre"), reply
        state = await srv.hol_state_at(line=target, session=session, suspect_after=1, wait=60)
        assert "No goals (proof complete)" in state, state
        # An edit above it replays `pre`, which took 4s: it counts from 8s.
        text = text.replace("simp[]\nQED\n\nTheorem pre", "rw[]\nQED\n\nTheorem pre")
        script.write_text(text)
        state = await srv.hol_state_at(line=target, session=session, suspect_after=1)
        assert "No goals (proof complete)" in state, state
    finally:
        await srv.hol_stop(session=session)


async def test_a_local_blocks_budget_is_per_theorem_in_it(tmp_path, monkeypatch):
    from hol4_mcp import hol_cursor
    monkeypatch.setattr(hol_cursor, "PER_THEOREM_TIMEOUT", 3.0)
    two = LOCAL_SCRIPT.format(tac=_sleep_tac(2)).replace(
        "end\n", "Theorem slow_local2:\n  T\nProof\n  " + _sleep_tac(2) + " >> simp[]\nQED\nend\n", 1)
    script = _write(tmp_path, two)
    session = "sr_local_two"
    try:
        state = await srv.hol_state_at(line=_line(two, "QED", 3), file=str(script),
                                       session=session, timeout=120)
        assert "No goals (proof complete)" in state, state
    finally:
        await srv.hol_stop(session=session)
