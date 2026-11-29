"""A file saved while a navigation or check is running: the call's verdict is
about the text it read, so the reply says the file has changed since."""
import asyncio

from hol4_mcp import hol_mcp_server as srv

SCRIPT = """\
Theory midcall

Theorem slow:
  T
Proof
  (fn g => (OS.Process.sleep (Time.fromSeconds 4); ALL_TAC g)) >> simp[]
QED

Theorem later:
  T /\\ T
Proof
  conj_tac >> simp[]
QED
"""

NOTICE = "changed while this call ran"


def _line(text, needle):
    return next(i for i, ln in enumerate(text.split("\n"), 1) if needle in ln)


async def _warm(script, session):
    """Start the session, so the timed call reads the file at once and spends
    its time replaying `slow`."""
    state = await srv.hol_state_at(line=_line(SCRIPT, "conj_tac"), col=3, file=str(script),
                                   session=session)
    assert "=== Goal" in state, state


async def _edit_while(call, script):
    task = asyncio.create_task(call)
    await asyncio.sleep(2.5)
    assert not task.done(), await task
    script.write_text(script.read_text().replace("conj_tac >> simp[]", "simp[]"))
    return await task


async def test_a_navigation_reports_an_edit_made_while_it_ran(tmp_path):
    script = tmp_path / "midcallScript.sml"
    script.write_text(SCRIPT)
    session = "midcall_nav"
    try:
        await _warm(script, session)
        slow_end = _line(SCRIPT, "OS.Process.sleep") + 1
        state = await _edit_while(
            srv.hol_state_at(line=slow_end, col=1, session=session), script)
        assert "No goals" in state and NOTICE in state, state
        # The next call reads the edited file: no notice.
        state = await srv.hol_state_at(line=_line(SCRIPT, "Theorem later") + 3, col=3,
                                       session=session)
        assert "=== Goal" in state and NOTICE not in state, state
    finally:
        await srv.hol_stop(session=session)


async def test_a_check_reports_an_edit_made_while_it_ran(tmp_path):
    script = tmp_path / "midcallScript.sml"
    script.write_text(SCRIPT)
    session = "midcall_check"
    try:
        await _warm(script, session)
        result = await _edit_while(
            srv.hol_check_proof(theorem="slow", session=session), script)
        assert "Status: OK" in result and NOTICE in result, result
    finally:
        await srv.hol_stop(session=session)
