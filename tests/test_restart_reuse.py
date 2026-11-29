"""A HOL restart (stop, restart, setenv) starts from the previous session's
saved states of the script when nothing they depend on changed — the same
`hol`, SML helpers, direct dependencies and loaded modules — instead of
reloading the dependencies and replaying the prefix; any such change, and a
fresh check, loads cold."""
import os
import re
import time

import pytest

from hol4_mcp import hol_cursor
from hol4_mcp import hol_mcp_server as srv
from hol4_mcp.hol_cursor import FileProofCursor


def _script(directory, log, ancestors=""):
    header = (f'Theory reuse\nAncestors\n  {ancestors}\n\n' if ancestors else
              'open HolKernel Parse boolLib bossLib;\n\nval _ = new_theory "reuse";\n\n')
    counted = (f'fun counted g = (let val s = TextIO.openAppend "{log}" in '
               f'TextIO.output (s, "run\\n"); TextIO.closeOut s end; ALL_TAC g);\n\n')
    theorems = "".join(f"Theorem t{i}:\n  T\nProof\n  counted >> simp[]\nQED\n\n"
                       for i in range(1, 7))
    path = directory / "reuseScript.sml"
    path.write_text(header + counted + theorems)
    return path


def _runs(log):
    return len(log.read_text().splitlines()) if log.exists() else 0


def _line(path, needle):
    return next(i for i, ln in enumerate(path.read_text().split("\n"), 1) if needle in ln)


@pytest.fixture
def every_theorem_saves(monkeypatch):
    monkeypatch.setattr(FileProofCursor, "SAVESTATE_EVERY", 1)


async def _into_t6(script, session):
    return await srv.hol_state_at(line=_line(script, "Theorem t6") + 3, col=3,
                                  file=str(script), session=session)


async def test_a_restart_with_another_heap_starts_from_the_saved_prefix(tmp_path,
                                                                       every_theorem_saves):
    log = tmp_path / "runs.log"
    script = _script(tmp_path, log)
    session = "reuse_restart"
    try:
        state = await _into_t6(script, session)
        assert "=== Goal" in state and _runs(log) == 5, state
        restarted = await srv.hol_setenv({"HOL4_MCP_MAXHEAP_MB": "3072"}, session=session)
        assert "ERROR" not in restarted, restarted
        state = await _into_t6(script, session)
        assert "=== Goal" in state, state
        assert "Reused the state" in state and "(t5)" in state, state
        assert _runs(log) == 5, "the prefix replayed although its saved state was reused"
        assert srv._sessions[session].session.maxheap_mb == 3072
        # The reused heap is a working one: the next theorem replays on it.
        state = await srv.hol_state_at(line=_line(script, "Theorem t6") + 4, col=1,
                                       session=session)
        assert "No goals" in state, state
    finally:
        await srv.hol_stop(session=session)
        srv._session_envs.pop(session, None)


@pytest.mark.parametrize("change", ["helpers", "ancestor"])
async def test_a_changed_dependency_loads_cold(tmp_path, monkeypatch, every_theorem_saves,
                                               change):
    log = tmp_path / "runs.log"
    if change == "ancestor":
        (tmp_path / "upScript.sml").write_text(
            "Theory up\n\nTheorem up_thm:\n  T\nProof\n  simp[]\nQED\n")
        built = await srv.holmake(str(tmp_path), target="upTheory", timeout=300)
        assert "Build succeeded" in built, built
        script = _script(tmp_path, log, ancestors="up")
    else:
        script = _script(tmp_path, log)
    session = f"reuse_{change}"
    try:
        assert "=== Goal" in await _into_t6(script, session)
        await srv.hol_stop(session=session)
        if change == "helpers":
            monkeypatch.setattr(hol_cursor, "_helpers_hash", lambda: "changed")
        else:
            uo = next(tmp_path.glob("**/upTheory.uo"))
            later = time.time() + 10
            os.utime(uo, (later, later))
        state = await _into_t6(script, session)
        assert "=== Goal" in state and "Reused" not in state, state
        assert _runs(log) == 10
    finally:
        await srv.hol_stop(session=session)


def _theory(directory, name, ancestors="", body="Theorem {n}_thm:\n  T\nProof\n  simp[]\nQED\n"):
    header = f"Theory {name}\n" + (f"Ancestors\n  {ancestors}\n" if ancestors else "")
    path = directory / f"{name}Script.sml"
    path.write_text(header + "\n" + body.format(n=name))
    return path


async def test_another_script_of_the_directory_cannot_stand_in_for_the_saved_state(tmp_path):
    """Scripts of one directory share its checkpoint directory: a session of
    one must not leave another's saved dependency state holding its deps."""
    _theory(tmp_path, "up")
    a = _theory(tmp_path, "a", ancestors="up")
    built = await srv.holmake(str(tmp_path), target="aTheory", timeout=300)
    assert "Build succeeded" in built, built
    b = _theory(tmp_path, "b", ancestors="a")
    session = "reuse_sibling"
    try:
        for script in (a, b, a):
            state = await srv.hol_state_at(line=_line(script, "Proof") + 1, col=3,
                                           file=str(script), session=session)
            assert "=== Goal" in state and "already exists" not in state, state
    finally:
        await srv.hol_stop(session=session)


async def test_a_rebuilt_ancestor_in_another_directory_loads_cold(tmp_path):
    """Navigating in a script, then in its ancestor's directory, rebuilding the
    ancestor with a changed definition and coming back: the definition the
    session holds is the rebuilt one."""
    up = _theory(tmp_path, "up", body="Definition c_def:\n  c = (1:num)\nEnd\n\n"
                 "Theorem c_thm:\n  c = c\nProof\n  simp[]\nQED\n")
    built = await srv.holmake(str(tmp_path), target="upTheory", timeout=300)
    assert "Build succeeded" in built, built
    sub = tmp_path / "sub"
    sub.mkdir()
    (sub / "Holmakefile").write_text("INCLUDES = ..\n")
    down = _theory(sub, "down", ancestors="up",
                   body="Theorem down_thm:\n  c = c\nProof\n  simp[]\nQED\n")
    session = "reuse_rebuilt"
    try:
        line = _line(down, "Proof") + 1
        assert "=== Goal" in await srv.hol_state_at(line=line, col=3, file=str(down),
                                                    session=session)
        state = await srv.hol_state_at(line=_line(up, "Proof") + 1, col=3, file=str(up),
                                       session=session)
        assert "ERROR" not in state, state
        up.write_text(up.read_text().replace("(1:num)", "(2:num)"))
        built = await srv.holmake(str(tmp_path), target="upTheory", timeout=300)
        assert "Build succeeded" in built, built
        state = await srv.hol_state_at(line=line, col=3, file=str(down), session=session)
        assert "=== Goal" in state, state
        held = await srv.hol_send("concl upTheory.c_def;", session=session)
        assert "“c = 2”" in held, (state, held)
    finally:
        await srv.hol_stop(session=session)


async def test_an_ancestor_deep_in_a_long_load_path_is_stamped(tmp_path):
    """A project with more load-path entries than Poly/ML prints of a list
    (holproject.toml puts every project directory there): rebuilding an
    ancestor found past that point loads cold, with the rebuilt definition."""
    updir = tmp_path / "updir"
    updir.mkdir()
    up = _theory(updir, "up", body="Definition c_def:\n  c = (1:num)\nEnd\n")
    built = await srv.holmake(str(updir), target="upTheory", timeout=300)
    assert "Build succeeded" in built, built
    sub = tmp_path / "sub"
    sub.mkdir()
    fillers = [f"../d{i:03d}" for i in range(120)]
    for filler in fillers:
        (sub / filler).resolve().mkdir()
    (sub / "Holmakefile").write_text("INCLUDES = " + " ".join([*fillers, "../updir"]) + "\n")
    down = _theory(sub, "down", ancestors="up",
                   body="Theorem down_thm:\n  c = c\nProof\n  simp[]\nQED\n")
    session = "reuse_deep"
    line = _line(down, "Proof") + 1
    try:
        assert "=== Goal" in await srv.hol_state_at(line=line, col=3, file=str(down),
                                                    session=session)
        where = await srv.hol_send(
            'SOME (Lib.index (String.isSuffix "updir") (!loadPath), length (!loadPath)) '
            'handle _ => NONE;', session=session)
        found = re.search(r"SOME \((\d+), (\d+)\)", where)
        assert found and int(found.group(1)) >= 100, where
        await srv.hol_stop(session=session)
        up.write_text(up.read_text().replace("(1:num)", "(2:num)"))
        built = await srv.holmake(str(updir), target="upTheory", timeout=300)
        assert "Build succeeded" in built, built
        state = await srv.hol_state_at(line=line, col=3, file=str(down), session=session)
        assert "=== Goal" in state and "Reused" not in state, state
        held = await srv.hol_send("concl upTheory.c_def;", session=session)
        assert "“c = 2”" in held, held
        # A rebuild while the session is live is detected the same way.
        up.write_text(up.read_text().replace("(2:num)", "(3:num)"))
        built = await srv.holmake(str(updir), target="upTheory", timeout=300)
        assert "Build succeeded" in built, built
        state = await srv.hol_state_at(line=line, col=3, file=str(down), session=session)
        assert "ancestor upTheory rebuilt" in state, state
        held = await srv.hol_send("concl upTheory.c_def;", session=session)
        assert "“c = 3”" in held, held
    finally:
        await srv.hol_stop(session=session)


async def test_a_fresh_check_never_reuses(tmp_path, every_theorem_saves):
    log = tmp_path / "runs.log"
    script = _script(tmp_path, log)
    session = "reuse_fresh"
    try:
        assert "=== Goal" in await _into_t6(script, session)
        await srv.hol_stop(session=session)
        result = await srv.hol_check_proof(theorem="t6", file=str(script), session=session,
                                           fresh=True)
        assert "Status: OK" in result, result
        assert _runs(log) == 5 + 6, _runs(log)
    finally:
        await srv.hol_stop(session=session)
