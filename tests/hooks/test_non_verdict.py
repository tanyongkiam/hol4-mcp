"""A navigation or check reply that carries no verdict on the proof (its job
is still running, or it was refused, replaced, stopped or out of its wait=)
is neither a failure nor a pass to the hooks that read verdicts: H6 keeps
its count of failed checks, H25 records no validation."""
import json
import sys
import time
from pathlib import Path
from types import SimpleNamespace

HOOKS = Path(__file__).resolve().parents[2] / "hooks"
sys.path.insert(0, str(HOOKS))

from hook_payload import is_non_verdict  # noqa: E402
from hol4_mcp import hol_mcp_server as srv  # noqa: E402

SESSION = "nv-session"


def _failed(theorem):
    return (f"Theorem: {theorem}\nLines: 5-9\n\nStatus: FAILED at step 1/2 (120ms)\n\n"
            f"=== Failing tactic ===\nsimp []\n\nRemaining: 1 goal\n")


def _h6(run_hook, output, theorem="foo"):
    code, _, out = run_hook("h6_check_proof_failure.py", "mcp__hol4__hol_check_proof",
                            {"theorem": theorem}, event="PostToolUse",
                            tool_response=output, session_id=SESSION)
    assert code == 0
    return json.loads(out)["hookSpecificOutput"]["additionalContext"] if out.strip() else ""


def _job(tool="hol_check_proof"):
    job = srv._Job(key="default", tool=tool, request=(), call=f"{tool}(theorem='foo')",
                   file=None, file_hash=None)
    job.detached_at = time.monotonic()
    job.running = "foo step 2 (line 9)"
    return job


def _server_replies():
    """Each non-verdict reply the server writes, from its own text functions."""
    job = _job()
    item = {"what": "foo step 2 (line 9)", "elapsed": 61.0}
    expired, cancelled = _job(), _job()
    expired.task = SimpleNamespace(cancelled=lambda: False,
                                   result=lambda: ("cancelled", "recovered", "wait"))
    cancelled.task = SimpleNamespace(cancelled=lambda: True)
    return [
        srv._job_text(expired),
        srv._job_text(cancelled),
        srv._still_running_text(job, item),
        srv._refusal_text(job, "hol_send"),
        srv._cancelled_call_text("hol_check_proof", "recovered", "superseded"),
        srv._cancelled_call_text("hol_check_proof", "recovered", "orphaned"),
        srv._cancelled_call_text("hol_check_proof", "recovered", "interrupt"),
        srv._cancelled_call_text("hol_check_proof", "stopped", "stop"),
    ]


def test_every_non_verdict_reply_of_the_server_is_recognised():
    for reply in _server_replies():
        assert is_non_verdict(reply), reply
        # As the MCP result carries it: the text after other string leaves.
        assert is_non_verdict("text\n" + reply), reply


def test_verdicts_are_not_taken_for_non_verdicts():
    for reply in (_failed("foo"), "Theorem: foo\n\nStatus: OK (50ms, 2 steps)\n",
                  "TIMEOUT: state_at exceeded its overall 300s budget"):
        assert not is_non_verdict(reply), reply


def test_still_running_between_two_failed_checks_keeps_h6s_count(run_hook):
    _h6(run_hook, _failed("foo"))
    still = srv._still_running_text(_job(), {"what": "foo step 2 (line 9)", "elapsed": 61.0})
    assert _h6(run_hook, still) == ""
    assert "RULE C" in _h6(run_hook, _failed("foo"))


def test_a_non_verdict_records_no_validation_for_h25(run_hook, tmp_path):
    script = tmp_path / "fooScript.sml"
    script.write_text("Theorem foo:\n  T\nProof\n  simp[]\nQED\n")
    reply = ("STILL RUNNING: foo step 0 (line 4) has run 61s. This is not a verdict.\n"
             "Theorem: foo\nStatus: OK (1ms, 1 steps)\n")
    code, _, out = run_hook("h25_proof_text_sweep.py", "mcp__hol4__hol_check_proof",
                            {"theorem": "foo", "file": str(script)}, event="PostToolUse",
                            tool_response=reply, session_id=SESSION)
    assert code == 0 and out.strip() == "", out
    state = tmp_path / "home" / ".claude" / "hook-state" / SESSION / "h7_validations.json"
    assert not state.exists(), state.read_text()
