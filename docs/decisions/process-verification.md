# Current decisions: process, verification

This page continues [process.md](process.md) with how a change is verified.
The human approved these practices on 2026-11-24, as the plan of #287.

## A change does not edit its judge

Three judges vouch for the model: the Lean kernel, the pinned compiler through
its recorded results, and the tests. No change edits the judge that vouches
for it (ADR-2026-11-24-1328). The `judged-results` hook,
`scripts/check_judged_results.py`, enforces this on each PR (#288). It looks
only at a change that touches `lean/MojoGrimoire/`, and fails it when it

- changes or drops a recorded result of the suite, the sweep or
  `tests/gm/`. A result belongs to the text and the input of its program. So
  a program may move or be renamed, as when probes join the suite, but an
  edited program counts as a new one, and the old one as dropped;
- excuses a program, in `known.json` or in the `suite_programs` of a compiler
  bug's record, by an entry that `main`'s decision log does not have yet;
- changes a function that decides what counts as agreement. The script lists
  them by name in `AGREEMENT`; comments and docstrings do not count.

It lets through what keeps the judge at least as strict: new programs with
their results, programs that leave a list, a class for a rejection recorded
without one, and a new pattern in `diagnostics.json`, since the
`conformance-test` hook fails when a pattern moves a recorded class. A
compiler bug's record that excuses no program, such as a draft, passes too.
The `behind-list` hook guards the lists of what the model is behind on.

A change that needs both sides lands as two PRs:

- **To record a probe again or drop it**, land that first. If the model then
  disagrees, the same PR lists the probe in the sweep's `behind.json`.
- **To depart from the compiler by a new entry of the decision log**, land the
  entry first, then the model with its lines in `known.json`. Listing a
  program before the model departs fails `check`, since the program agrees,
  and departing before it is listed fails too, so those two stay together.
- **A move of the pin** changes `Reference.lean`, which names the version and
  is no model code to the hook. Comments in other modules that name the old
  version follow in a PR of their own.

A program of the suite cannot be recorded again apart from a move of the pin
when the model would then disagree: only such a move adds to the suite's
`behind.json`. None of the 159 changes to the model from 2026-12-14 to
2026-12-25 needed it. If one does, it is a question for the human.

`main`'s copy of the script judges a PR, so a PR that changes the script is
judged by the old rules, and the new ones hold once it has merged. The hook
does not run on the queue's draft PRs, which may join a PR that records
results with one that changes the model. Of those 159 changes, 16 would have
failed: one moved the pin, 12 recorded probes again or dropped some, two
changed the comparison, and one brought its own decision-log entries.

Rejected: CODEOWNERS on the recorded results, since with one maintainer an
owner's review adds no second judge. Rejected too: excusing a program only in
a PR that changes no model code, which would leave a fix that departs from a
bug in a program of the suite with no way to land. Two of the 159 did that.

## Verified by

Each PR's body has a section `## Verified by` that names the judges of the
change, one to a line, so that a reviewer and the next agent see at a glance
what vouches for it (#289):

- `proved:` the theorems, by name;
- `compiler-checked:` the programs, of the suite, the sweep or generated,
  that pin the change against the compiler, and where their results were
  recorded;
- `tested:` the tests or `#guard`s;
- `none:` the reason, such as a change to documents only. It stands alone.

The step beside the title's in `.github/workflows/pr-title.yml` runs the
manual hook `verified-by`, `scripts/check_verified_by.py`, on the body. It
fails when the section is missing, names no judge, or names one and says
nothing after it. It cannot tell whether the claim is true, which the review
does. The step is in the job `PR title`, which the ruleset and the queue
require, so no PR merges without the section. The PRs of bots, which do not
write it, skip the step. `sorry` needs no line here: it fails the build
(ADR-2026-11-15-1906).

## One skill for the checks

`.claude/skills/verify/SKILL.md` says what an agent checks before a push, what
it leaves to CI and which commands need the compiler (#290). It adds no check.

Until 2026-12-31 it asked for every check before a push, the slow ones
included. Eight features at once then waited hours for one another on one
machine, for checks that CI ran again in 74 minutes. The human ruled that day
that GitHub's runners do that work: an agent builds the executable, runs its
feature's probes and the fast hooks, opens a draft PR, and repairs here only
what CI finds. CI builds the spec only in the merge queue, so the agent
[asks CI for it](process-ci.md#the-spec-on-request) once, before the PR is
marked ready.

## Three failed rounds, then stop

After three failed rounds on the same proof, the same fix or the same review
finding, the agent stops. It files a `human-ready` issue, or updates the one
there is, with what it tried and why each round failed, and continues other
work. The human approved this on 2026-11-24 (#291).

- A round is one attempt that was built and checked, or one review that sent
  the PR back.
- The agent never weakens a theorem, adds a `known.json` entry or narrows the
  suite to get past the third round.
- The rule stops retries, not size. Work that is large but advances goes on,
  in parts ([one issue, several PRs](process.md#one-issue-several-prs)).

An agent that keeps retrying burns time and can drift into weakening what it
has to show. #202 needed three deep reviews, each with new findings, before
the human ruled that issues split into parts.

## Repeated misses become rules

When a review finds the same kind of mistake in a second PR, the agent
proposes a rule for `AGENTS.md`, or a check, in a `human-ready` issue that
names both PRs. The human rules, and only then does the rule land. The human
approved this on 2026-11-24 (#291).
