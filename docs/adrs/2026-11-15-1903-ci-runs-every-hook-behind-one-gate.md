# CI runs every pre-commit hook, one job per suite, behind one gate job named pre-commit

Status: accepted
Tier: direction; area: process

## Decision

- Every check is a hook of `.pre-commit-config.yaml`, which keeps local and CI
  one list. CI runs each suite of hooks as its own job of
  `.github/workflows/ci.yml`: `static`, `lean` and `spec` today.
- One step per hook:
  `uvx pre-commit@4.6.2 run ID --all-files --verbose --show-diff-on-failure`,
  with `--hook-stage manual` for the slow suite hooks. Each step runs even
  when one before it failed. No job sets `SKIP`.
- A gate job, `pre-commit`, needs every suite job, always runs, and passes
  only when each of them succeeded. It is the check that the ruleset
  requires (ADR-2026-11-15-1900).
- CI runs in two steps. A pull request, drafts included, runs every suite.
  Mergify's merge queue runs them again on `main` with the PR merged into it,
  and a second gate job, `Full suite`, needs every suite job, runs only on
  the queue's branches `mergify/merge-queue/*`, and passes only when every
  suite passed and `spec` ran. Mergify requires `Full suite` before it
  merges. A push to `main` skips `spec`, which the Pages workflow renders.
  The human chose the two steps on 2026-12-09, with `spec` in the queue
  alone, and moved `spec` to pull requests too on 2026-12-31.
- The `ci-hooks` hook fails when the config, the workflows' steps and the
  gates disagree. A new hook needs a step in one job, and a new job a place in
  the `needs` of both gates.
- In CI, each test suite writes its counts to the job summary and the log.
- Commits and the smoke test before a push run the fast hooks. The human
  moved the four slow suite hooks to the manual stage on 2026-12-11 (#1045).
  CI runs them at the stages above, and a worker can run any of them locally
  by id with `--hook-stage manual`.

The human asked on 2026-11-15 for this repository to follow funk's setup.

## Why

A suite per job shows each suite as its own check with its own counts, and
runs them in parallel. One gate keeps the ruleset fixed as suites are added.
The queue's run is the only one that checks the code that lands, and a gate
that exists only in the queue fails closed. Agents leave the slow hooks to
CI, so a pull request runs all of them: one that ran in the queue alone would
fail there first, and hold it.

## Rejected alternatives

- **Require each suite's check in the ruleset.** Every new job would need a
  ruleset change.
- **Checks written directly in workflows.** Local runs and CI would drift.
- **Only the static checks on a pull request.** A broken proof would first
  fail in the queue and hold it for a full run.
