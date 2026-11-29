# Suspected: long hol_state_at navigations become opaque background tasks; agent idled on them

Context: cake-master, `compiler/backend/reg_alloc/proofs/linear_scanProofScript.sml`
(~6000 lines), after editing `linear_scanScript.sml` (rebuilt ancestor) and several
theorems in the proof file.

## 1. Default navigation budget exceeds the client's foreground window (suspected rough edge)

- Tool: `hol_state_at` with no `timeout=`. Correction (2026-11-29): the server default is
  300 s (`budgets.py`); the 3000 s came from `HOL_STATE_AT_TIMEOUT=3000` in this machine's
  MCP launcher config. Both exceed the client's 120 s foreground window.
- Observed: after 120 s the client moved the call to the background
  (`still running after 120s ... moved to the background as task ...`).
  `McpTaskCheck` on it returns "Its server gives no status for it". The agent then
  has no position, no prefix/target split and no partial goal until the call ends,
  up to 3000 s later.
- Instance: navigation past `QED` of `linear_scan_reg_alloc_correct` (line 6044) ran
  for many minutes and was eventually stopped by hand. A bounded re-probe at line 5931
  with `timeout=100` returned a proper TIMEOUT diagnosis (`prefix=0.0s, target=100.0s`)
  inside the foreground window, which was the useful answer.
- Expected: a default budget below the client's foreground cutoff, or the tool
  docstring/MCP instructions telling agents to pass `timeout=` below ~110 s, so
  that a slow (usually looping) target surfaces as a TIMEOUT diagnosis rather than
  as a silent background task.
- Impact: the agent waited on the background task across many `/goal` stop-hook
  wake-ups, burning user turns with "still waiting" replies.
- Untested: whether the 3000 s default is intended for cold prefixes only. A
  cold-start navigation in this session took 335 s total, of which 334 s was startup
  and dependency load, which also exceeds 120 s.

## 2. (Fixed 2026-11-29, tests/test_midcall_edit.py: navigations and checks now say when the file was saved while they ran.)

## 3. Missing capability: no blocking wait for a navigation that legitimately exceeds 120 s

- `holmake` has `detach=True` + `hol_build_status(job, wait=100)`, so a long build is
  followed inside one turn. Navigation tools (`hol_state_at`, `hol_goals`,
  `hol_check_proof`) have no equivalent. Once the client backgrounds one (any call
  over 120 s, e.g. a cold start: 334 s startup + dependency load here), the agent can
  only end its turn and wait for the notification. Under a `/goal` stop hook, ending
  the turn makes the hook re-wake the agent repeatedly with nothing to do (observed
  here many times in a row).
- Wanted: `detach=True` on navigation tools plus a status call with `wait=` (as for
  builds), or a server-side way to block on an in-flight navigation for up to ~100 s.
- Unverified: whether a cold prefix load interrupted by a bounded `timeout=` keeps
  its progress, so that retrying with bounded timeouts converges, or restarts from zero.

## 4. Agent errors (mine, recorded at the user's request; not MCP defects)

- Waited on a backgrounded navigation instead of re-probing with a bounded `timeout=`.
  The skill already covers this (a probe over 2 minutes that is not a cold start
  means shrink the replayed unit).
- Launched `holmake` on the proof theory before every edited theorem had passed its
  per-theorem check (RULE A violation); the user rejected the call.
- Asked the user how to wait, mid-goal, instead of diagnosing the slow theorem.

## Resolution (2026-11-29), pending one live check

- Client: the 120 s move is Claude Code's `CLAUDE_CODE_MCP_AUTO_BACKGROUND_MS` (default
  120000); `~/.claude/settings.json` now sets it to 86400000, so a long call stays in the
  foreground for its whole run: one call, one reply, no turn end, no goal-hook wake-ups.
- Server: long tools send a progress notification every `HOL4_MCP_PROGRESS_INTERVAL` (20 s)
  naming the active phase. Claude Code aborts a stdio call that sends nothing for 30 min,
  which a 3000 s navigation would otherwise hit. Tests: `tests/test_heartbeat.py`.
- Builds (§3): `hol_build_status(wait=)` is no longer capped at 100 s, so a detached build
  is two calls, no polls.
- Still to verify live, after a Claude Code restart: a navigation over 120 s returns in the
  foreground, and the progress shows in the spinner. Remove this report once it does.
- Open for the user: a looping target now holds the foreground for its whole budget
  (`HOL_STATE_AT_TIMEOUT=3000` here, 50 min); only that budget or the user's Esc ends it.
