# Current decisions: process, CI and checks

This page continues [process.md](process.md) with CI and its checks.

## One list of checks, one gate

Every check is a hook of `.pre-commit-config.yaml`, which keeps local and CI
one list (ADR-2026-11-15-1903). `.github/workflows/ci.yml` runs each hook in
one step of one job:

- `static`: the file checks, the ADR checks, the Python tests of the scripts,
  the linters and formatters (typos, ruff, shellcheck, actionlint, zizmor);
- `lean`: `lean-build`, which builds `lean/` with `--wfail` and so runs the
  Lean tests and the axiom check (ADR-2026-11-15-1906); `conformance`, which
  runs the model on the conformance suite
  ([conformance.md](conformance.md#the-suite)); `appendix`, which finds the
  [entries of Appendix A](conformance-pin.md#the-examples-of-appendix-a) that
  are out of date;
- `spec`: the hook `spec`, which renders the spec, only in the merge queue,
  below.

No job of `ci.yml` runs the pinned-statement check. The nightly `proofs` hook
checks the texts of the soundness statements
([lean-model-trust.md](lean-model-trust.md#every-night)).

Five hooks run in separate workflows. `.github/workflows/kernels.yml` runs
the manual-stage `kernels` hook nightly on `main`
([lean-model-trust.md](lean-model-trust.md#independent-kernels)), and
`.github/workflows/proofs.yml` runs the manual-stage `proofs` hook, which
builds the proofs that hold, in `proofs/`, against the model, nightly on `main`
([lean-model.md](lean-model.md#the-proofs-in-a-package-of-their-own)); a
failure of either blocks nothing. The title and body hooks run as described
below. `.github/workflows/nightly-mojo.yml` runs no hook: each week it runs
the suite on the newest Mojo nightly and posts what changed to #1606
([conformance-pin.md](conformance-pin.md#the-weekly-run)). Nor does
`.github/workflows/spec.yml`, which renders the spec
[on request](#the-spec-on-request).

The gate job `pre-commit` needs both, always runs, and passes only when both
passed. It is the check that the ruleset requires. `.github/workflows/pr-title.yml`
runs `conventional-pre-commit` on the PR title and the manual-stage
`verified-by` on its body as the `PR title` check, and
`.github/workflows/pr-body.yml` runs the manual-stage `pinned-pr-body` on the
PR's body as the `PR body` check, which no rule requires: the human reads it
before queueing a PR that changes a pinned statement
([lean-model-trust.md](lean-model-trust.md#widening-a-fragment)). The
`ci-hooks` hook requires each hook in exactly one step, with a stage the
hook supports. It requires suite hooks, including new manual-stage hooks, to
run on all files in suite jobs of `ci.yml`. The gate must depend on every
suite job.

Rejected: requiring each job's check in the ruleset, so that every new job
would need a ruleset change.

## Pull requests and the queue

CI runs in two steps, as Mergify's two-step CI does
(ADR-2026-11-15-1903). On a pull request, `ci.yml` runs every hook but
`spec`, 74 minutes for a feature on 2026-12-31, so that the PR's author learns soon whether the
model builds, its kernels replay, the conformance suite agrees and the pinned
statements hold. Mergify queues a ready PR only once its `pre-commit` and
`PR title` checks passed.

Mergify then checks it in a draft PR of `main` with its batch, up to four
queued PRs, merged into it, on a branch `mergify/merge-queue/*`; a second
batch may run on top of the first. There `ci.yml` runs every hook, `spec`
included, in a job `Spec` beside the Lean suite, and the job `Full suite`, which
passes only when every suite passed and `spec` ran. Mergify merges the batch's PRs only when
`Full suite` passed on the draft PR; when it fails, Mergify splits the batch
to find the PR that broke it. Anywhere else that job is skipped, which
no rule counts as a pass, so if Mergify ever checked a PR in place, or its
queue branches changed their prefix, nothing would merge rather than merge
unrendered. The `ci-hooks` hook checks that `Full suite` needs every suite
job and runs on queue branches alone. The ruleset still requires `pre-commit`,
which on the PR's own head is the first step.

The `judged-results` hook skips the queue's draft PRs and pushes to `main`
([why](process-verification.md#a-change-does-not-edit-its-judge)).

The `PR title` and `PR body` jobs skip the queue's draft PRs. Mergify writes
those titles and bodies, neither reaches `main`, and it edits the body about
every 30 seconds while the checks run. Until 2026-12-22 each edit started both
jobs, which made 1,272 of their 1,510 runs. The ruleset takes a skipped
`PR title` as a pass, but `check-success` in `.mergify.yml` does not, so
`PR title` stands in the `queue_conditions`, which read the PR itself, and
must stay out of the `merge_conditions`, which read the draft PR: there it
would stop every merge.

A push to `main` runs `ci.yml` without `spec` too: it rebuilds `lean/` from
scratch and saves the build for pull requests, and re-runs the cheap checks.
A newer push never cancels it, but waits, and replaces any push that waited
before it. While it did cancel, eight pushes in a row on 2026-12-22 saved no
build for almost three hours, and pull requests that changed only documents
rebuilt the model.
`.github/workflows/pages.yml` renders the spec from every push to `main`.

A PR that finds the queue empty waits 30 seconds for others to join its batch
(`batch_max_wait_time`). It was five minutes until 2026-12-22, a seventh of
the 36 minutes that the median PR took from ready to merged, and four of 60
batches held a second PR.

Measured on 2026-12-09 over 300 runs: the `static` job took a minute,
`lean-build` five, `spec` ten, and every PR ran the full suite about four
times, on its pushes, in the queue and on `main`. The human chose this split
on 2026-12-09.

`spec` ran at the end of the `Lean suite` job until 2026-12-25. By then that
job took 70 minutes in the queue for a change of a core module: `lean-build`
32, `conformance` 4, `probes` 15 and `spec` 18. The job `Spec` builds
the model once more, without its tests, so that the queue waits for the longer
of the two jobs, not for their sum. Off the queue it skips every step and
passes, since `pre-commit` counts a skipped job as a failure. Rejected: handing
the Lean suite's build to the job `Spec`, which would start only when
`lean-build` is done and copy a gigabyte.

Rejected: only the `static` checks on a pull request, which would leave a
broken proof to be found in the queue, where it holds the queue for a full
run. Rejected too: skipping in the queue the checks that passed on the PR,
since the queue's merge of the PR with `main` is the code that lands, and
only it shows two PRs that break each other.

### No run on `main` is cancelled

GitHub marks a commit as failed when one of its jobs was cancelled, although
nothing failed. On 2026-12-23 newer pushes cancelled the jobs of `pages.yml`,
`explorer-service.yml` and `conflicts.yml`, and `main` looked broken after
most merges. So in every workflow that a push to `main` starts, a newer run
waits for the one in progress. The `concurrency` group belongs to the
workflow, not to a job: GitHub also cancels a run that waits when a newer one
arrives, and a workflow that waits has no jobs yet, so its commit shows
nothing. `ci.yml` still cancels the older run of a pull request.

## Hooks locally

`./scripts/ensure-hooks.sh` installs the `pre-commit` and `commit-msg` hooks.
Claude's `SessionStart` hook runs it, and its `PreToolUse` gate blocks edits
and shell commands until the hooks are installed. Nobody bypasses a check: no
`--no-verify`, no `SKIP=`, no overridden `core.hooksPath`.

Commits run the fast hooks. Before a push, run the smoke test,
`pre-commit run --all-files --hook-stage pre-push`, which runs the fast hooks
on every file.

The human moved `lean-build`, `spec`, `conformance` and `pinned-statements`
to the manual stage on 2026-12-11 (#1045); `pinned-statements` left the
hooks on 2026-12-13, with the proofs (ADR-2026-12-13-1321). CI runs them as described above.
Their feedback arrives after a push, when their CI steps run. Agents leave
them to CI, and [ask it for the spec](#the-spec-on-request) before they mark
a PR ready ([the skill](process-verification.md#one-skill-for-the-checks)). To reproduce
a failure, the skill has commands that do not build everything again.

## The spec on request

`gh workflow run spec.yml --ref BRANCH` renders the spec of a branch on CI.
The agent of a PR that changes the model runs it once, when the Lean is
final, so that a stale fingerprint is found before the queue, where it would
take the PR out and hold up its batch. The workflow gates nothing.

On 2026-12-31 the human ruled out both alternatives. Building the spec on the
agents' machine for each change kept it busy for hours, with eight features at
once. Building it on every pull request is a waste: it took 28 minutes of a
runner for each push, and only 72 of the last 150 PRs could change it.

## The Python test runner

Each Python test hook runs its tests through `scripts/run_unittests.py`, which
runs them as `python FILE` would and, in CI, writes one row of counts to the
job summary: tests run, passed, failed, errors and skipped. `lean-build` writes
the counts of `#guard`s, theorems and examples per library the same way,
through `scripts/suite_summary.py`.

## Mergify Test Engine

For pushes to `main` and same-repository PRs targeting it, including queue
PRs, CI sets `JUNIT_DIR` for the existing Python and conformance runs. It
skips reporting on forks and Dependabot PRs. Each Python test method and
each conformance program gets one JUnit case. A failed subtest fails its
method. Expected failures and the disagreements that a list excuses appear as skipped,
although they ran. An unexpected success still fails. Lean proofs and
guards run during the build and have no individual test results to upload.

The suite jobs share the reports as one-day artifacts. Only the
`pre-commit` job can request a GitHub OIDC token. It checks the suite
results first, then sends case names, outcomes and timings to Mergify,
even on a failed run. Diagnostics stay in the CI log. The Mergify trust
policy needs only CI Reporting on this public repository for
`.github/workflows/ci.yml` pushes and PRs with base `main`.

Uploads are advisory (#1313). Neither a quarantine nor a failed upload
changes the result of a hook or the gate. To verify receipt, open Test
Engine → Configuration → Uploads for `mojo-grimoire`.

## Caches

The `static` job caches `~/.cache/pre-commit`. The Lean toolchain and
Verso's build are cached together, keyed by `lean/lean-toolchain` and
`docs/spec/lake-manifest.json`; only a run that rendered the spec saves them,
so `pages.yml` saves them for `main`, whose caches every branch reads. On a pull request it restores
`lean/.lake/build` as `main` last built it, and Lake rebuilds what changed. A
push to `main` builds from scratch and saves the build, keyed by its commit. A
hit trusts Lake's traces, so code that adds a read at elaboration declares it
in the lakefile in the same PR; the list of `.lean` files that
`#check_axioms` walks is the target `sourcePaths`.

## Installer downloads

CI caches elan's installer download. Its pins, `ELAN_VERSION` and
`ELAN_SHA256`, are in the `env` of both the restore step and the install
step; a bump edits both. `scripts/ci-install.sh elan` downloads it only when
the restore found no copy, and checks its SHA-256 on every run before using
it.

Rejected: `leanprover/lean-action`. A checksummed elan tarball needs no
third-party action (ADR-2026-11-15-1905).

## Actions and dependencies

Every action is pinned to a commit SHA with its version in a comment.
Dependabot updates them weekly, after a 7-day cooldown, with the commit
prefix `ci`. Workflows default to `contents: read` and check out without
persisted credentials.
