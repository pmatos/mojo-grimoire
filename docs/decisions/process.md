# Current decisions: process

This page says what holds today for how mojo-grimoire is built and changed. It
is the record: when this page and an ADR it cites disagree, the page wins, and
the ADR is fixed or deleted (ADR-2026-11-15-1902).
[process-ci.md](process-ci.md) continues it with CI and its checks, and
[process-rule-loop.md](process-rule-loop.md) with how a feature's rule is
found and settled.

## Who decides what

Every agent follows one approval boundary, orchestrators included
(ADR-2026-11-15-1904).

- An unanswered direction question waits in a `human-ready` issue. A timeout or
  the human's absence never supplies an answer. Independent work continues.
- Ambition means finishing the agreed ticket scope. Additional work is filed
  separately. The human rules before a ticket widens.
- An agent asks before introducing new tooling or checking machinery,
  including hooks and verifiers, and before changing the roadmap.

Routine implementation choices, such as naming and test details, may proceed
within the ticket's scope. They are recorded. `AGENTS.md` holds these standing
rules. The human asked on 2026-11-15 for funk's practice to be adopted here.

Rejected: deciding a direction question and recording the choice afterward. In
funk, agents did so while the human was away.

## Direction: the roadmap

The roadmap is the human's document "Mojo Formal Semantics in Lean — Roadmap",
kept as written in [`docs/roadmap.md`](../roadmap.md); the human asked for the
copy on 2026-11-15. This page records where the project departs from it. Its
phases run from Phase 0, groundwork, to Phase 6, compile-time semantics,
with gates G0 to G5. v1 is gate G5. Changing the roadmap is a direction call
for the human. Phase 0 drops the roadmap's step of contacting the Isabelle
model's author, by the human's ruling of 2026-11-15. The roadmap puts every
disagreement with the compiler in the decision log; by the human's ruling of
2026-11-16, the log records only where the model departs from the compiler
([conformance.md](conformance.md#the-decision-log)). The roadmap also
classifies a mismatch as a spec decision; by the human's ruling of
2026-11-19, the only departure is a compiler bug. The roadmap builds Mojo
1.2.x from source at a pinned commit; by the human's ruling of 2026-11-19,
the reference is the latest nightly, pinned as a wheel checked by sha256
([semantics.md](semantics.md#the-reference), #160). Gate G2 asks for the
roadmap's second elaboration theorem, that elaborated programs are still
accepted, to be proved; by the human's ruling of 2026-12-07 it is tested
on every build instead, as the Isabelle work did, and G2 is the soundness
theorem with a clean axiom audit
([semantics-soundness.md](semantics-soundness.md), ADR-2026-12-07-0953).

By the human's ruling of 2026-12-13, a complete model comes before the
soundness proofs (ADR-2026-12-13-1320). A new gate, GM, a complete v1 model,
comes before G2: every construct of the roadmap's v1 scope runs in the
model or leaves the subset by a ruling, and the suite agrees with the
compiler except where `known.json` says otherwise. Until GM, work goes to
the language the model lacks, then to conformance at scale. By the human's
ruling of 2026-12-23, the proofs of epic #30 are repaired beside that work,
the easiest first, and no feature waits for them; they build nightly in
`proofs/` (ADR-2026-12-13-1321).
Rejected: keeping the proofs in every PR's build and only stopping new
ones, since every checker change still had to keep them building.

Phase 0 is done: gate G0 holds at the pin of the time, Mojo 1.2.0, as
[phase0-baseline.md](../conformance/phase0-baseline.md) records.

### Phase 1: the core calculus in Lean

The roadmap's Phase 1 ported the Isabelle model, retargeted its translator
and compared against its suite. That conflicts with the project's
independence (ADR-2026-11-15-1908), so the human approved this re-scoped
Phase 1 on 2026-11-15. In order:

1. The spec site, ported from funk (ADR-2026-11-15-2030), so that every module
   below lands with its readable section.
2. Abstract syntax, the static checker (accept, or reject with an error
   class) and ASAP elaboration in `MojoGrimoire.Core`, designed in our own
   terms, for the Micro-Mojo subset: structs, methods, the argument
   conventions, moves and copies, control flow and `Int`. Elaboration
   destroys each field of `self` inside `__deinit__` at its last use, as the
   compiler does: the human ruled on 2026-11-15 that the model gets the
   Isabelle model's two divergences (`d05`, `d13`) right from the start.
   Then lists and references: `List[T]` and indexing, `ref` bindings, and
   references returned with an origin (`-> ref[a, b] T`), with the lifetime
   extension that such a reference implies. The human added them to Phase 1
   on 2026-11-15 (#12). Arrays, `Array[T, N]`, came with the compiler's
   results: Mojo types an unannotated literal as an array, and the human
   ruled on 2026-11-16 that the model follows it (#27).
3. An executable big-step interpreter with fuel and explicit run-time
   errors.
4. A parser written in Lean from `.mojo` source to the abstract syntax, so
   that the model runs on a `.mojo` file directly, as the compiler does. The
   human chose a Lean parser over a separate tool on 2026-11-15.
5. Our own conformance suite in `tests/conformance/` and its runner. Expected
   results are recorded from the pinned compiler through the wrapper; CI
   compares the model with them.

Gate G1: the model agrees with the recorded compiler results on our suite.
The human agreed this gate on 2026-11-15, and removed an optional
cross-check from it on 2026-12-03.

Rejected: retargeting the Isabelle translator and passing its suite, which
would make the model depend on code and tests we may not reuse.

## How a change reaches main

Every change reaches `main` as a squash-merged pull request
(ADR-2026-11-15-1900). Two rulesets, versioned in `.github/rulesets/`,
enforce this. `main.json` requires a pull request, squash merges, linear
history and the `pre-commit` and `PR title` checks, and blocks force pushes
and deletion, for every actor, Mergify included. `main-updates.json` lets
only the Mergify app move `main`. So every PR merges through Mergify's queue
(`.mergify.yml`), which tests up to four queued PRs together on top of
`main` and squash-merges each of them once the batch passes. The human chose
batches on 2026-12-13, when one PR per 19-minute run left ready PRs waiting
for hours. Rejected: one PR per run, as before. Mergify queues each PR that is not a draft and that
the owner, `pmatos`, opened; agents open every PR as `pmatos`. A PR from
Dependabot, a fork or anyone else is queued by hand after review, so it
cannot merge unreviewed once its checks pass. The human ruled this on
2026-12-04 (#526). Mergify queues no PR, by itself, that changes the pinned
statements or what checks them; the human queues it
([lean-model-trust.md](lean-model-trust.md#who-approves)).

Rejected: one ruleset with Mergify as its bypass actor. A bypass skips every
rule of its ruleset, so Mergify's merges would escape squash-only and linear
history. Rejected too: auto-queueing every ready PR but Dependabot's, since
a ready PR from a fork would merge unreviewed once its checks pass.

1. Branch from an up-to-date `main`. Never commit on `main`.
2. Write commit messages as Conventional Commits; the `commit-msg` hook checks.
3. Open the PR as a draft (`gh pr create --draft`), with a title that is a
   Conventional Commit header: squash merging makes it the commit message on
   `main`. Body: what changed and why, `Closes #N`, or `Part of #N` for a
   part that does not finish the issue.
4. Once its review is done, mark it ready (`gh pr ready <N>`). Mergify then
   queues it, tests it with its batch on top of `main`, waits for the
   batch's checks and squash-merges it. Its update is a commit on the branch, so fetch before
   pushing to a queued PR. A ready PR re-enters the queue after every push,
   so turn it back into a draft (`gh pr ready --undo <N>`) before pushing
   work that still needs review. Mark it ready once its checks pass, not
   right after a push: of five PRs marked ready up to six seconds before their
   push's CI run began, Mergify kept seeing four as drafts, and queued none of
   the four by itself (2026-12-20 to 2026-12-22). Turning such a PR into a
   draft and back frees it. A PR from Dependabot, a fork or anyone else
   is queued by hand after review: check that its head commit
   (`gh pr view <N> --json headRefOid`) is the one reviewed, run
   `mergify queue add <N>`, then check the head again. A push takes such a
   PR out of the queue for good; review the new commits and queue it again.
5. Mergify tries its [Markdown strategy](https://docs.mergify.com/merge-queue/conflict-resolution/)
   on the semantics pages and spec entries named in `.mergify.yml` (#1313),
   and its JSON strategy on the sweep's `behind.json` lists. Edits to
   adjacent paragraphs or entries can keep both changes. Competing edits to
   the same words or entry, or a conflict in
   any other file, still need a person. With squash merging, Mergify can
   push a merge of `main` to an eligible ready PR if it resolves every
   conflict. It skips drafts, already queued PRs and Dependabot PRs.
   CI runs again after a push. Fetch and check the new head before pushing.
   Each time `main` moves or a PR is marked ready, the `Conflicts` workflow
   labels ready PRs that conflict with `main` `conflicts-with-main` and
   comments once. The label can predate a resolution. If the PR still
   conflicts, merge `main` into it by hand.
   `docs/adrs/INDEX.md` is generated: resolve every other conflict first,
   then run `python3 scripts/adr_index.py --write`. A resolution that only
   keeps one side, the other or both, and writes no new code, is pushed as it
   is; a PR opened as `pmatos` re-enters the queue, and any other is queued
   again by hand. A resolution that writes new code is new work: make the PR
   a draft before you push it, review it, say in a PR comment what the
   resolution changed, then mark it ready again. The human ruled this on
   2026-12-04, as for monk. Rejected: pushing every resolution as it is,
   which would merge a resolution's new code unreviewed. Never merge red, and
   never merge outside the queue.

The format is `type(scope)!: summary`, with the types `feat`, `fix`, `perf`,
`refactor`, `docs`, `test`, `build`, `ci`, `chore`, `style` and `revert`.

Rejected: commitlint, which jsse uses. It is a second implementation, in
Node, that could disagree with the local hook.

### Several agents at once

Several agents run on this repository at once, and the merge queue lands
PRs more slowly than they write them. On 2026-12-13 about fifty reviewed PRs
had waited as drafts for up to fourteen hours, ten conflicted with `main`,
and two agents had fixed the same issue (#1203 and #1265 for #1193). The
human chose these rules that day:

- The agent that reviewed a PR marks it ready once its checks pass; nobody
  holds a reviewed PR as a draft.
- An issue is claimed with `in-progress` (or the `sym:claimed` and
  `sym:running` labels of the tool that uses them), `agent-ready` comes off
  while it is claimed, and an issue that an open PR names is taken.
- Any number of open PRs may change the same module of `lean/`. Those whose
  Lean conflicts merge in the order they were opened, and a finished change
  opens as a draft at once to take its place (AGENTS.md has the command).
  The queue tests the merged tree, so this only saves rework. It replaces,
  on 2026-12-23, one open PR at a time on seven hot modules, which landed
  one an hour while 18 agents waited. Rejected: keeping a conflicting change
  local, where nobody saw it and later PRs kept passing it.
- An agent with four unmerged PRs, or any agent while more than fifteen
  ready PRs wait, starts no new issue and fixes conflicts and queue
  failures instead.

Rejected: holding reviewed PRs as drafts for an orchestrator to admit one at
a time, which left the queue idle about 22 of 48 hours while PRs waited.

### One issue, several PRs

A PR that changes the model stays small enough for one deep review to settle
it. When an issue needs more, it gets a short plan of parts, recorded on the
issue, and each part lands as its own PR, one at a time. Each part leaves
every program that agreed with the compiler on `main` still agreeing, and a
construct that a later part covers keeps `main`'s result until that part
lands. A part's body says `Part of #N`; only the last part closes the issue.
The human ruled this on 2026-11-20, after #191's single PR (#202) needed
three deep reviews and each round of fixes brought new findings.

Rejected: one PR per issue, which let #202 grow until no review could settle
it.

One exception holds for #96's parts, which report errors in the compiler's
tiers. Such a part may change a program from one rejection class to another,
even one that agreed on `main`, when the program agreed only because the
checker stopped before a construct that the model rejects and the compiler
accepts. The PR body lists each such program with the open issue that tracks
that wrong rejection. The exception never covers a run that becomes a
rejection, or the reverse. The probe sweep committed for #96 is its gate. The
human ruled this on 2026-11-22 (#96, Q10).

Rejected: holding each part until those issues are fixed, and excluding the
constructs.

The exception also covers a program whose new first error is one of the
type tier that the model gets wrong alone, by its order inside the tier or
by its class, where the compiler rejects that construct too, and a program
that agreed only through a temporary bridge to `main`'s order that a part
removes. The PR body lists each such program with its open issue, and the
probe sweep records it. The human ruled this on 2026-11-26 (#323), after
#96's parts showed that the tiers could not land otherwise.

Rejected: holding Part 4 until those issues are fixed, and counting only the
suite and the probe sweep as the gate.

A second exception holds for any PR, for a program of several statements
that agreed on `main` only by coincidence: `main` rejected one statement
wrongly, with the class that the compiler gives for another. A PR that fixes
the first statement may change such a program from one rejection class to
another. The PR body lists each such program with split evidence: the fixed
statement alone now agrees with the compiler, and the other statement alone
gives the same result on `main` and on the PR. It also names the open issue
that tracks the other statement. The exception never covers a run that
becomes a rejection, or the reverse, and never covers a suite program. The
human ruled this on 2026-11-22 (#260).

Rejected: an exception for #260 alone, and holding #260 until the other
statements are fixed.

The second exception also covers a program whose parts each agree with the
compiler alone, and which goes wrong only by the order of its errors: the
compiler reports a type error anywhere in the program before a later-pass
error, and the model does not yet (#96). The other part may be a statement,
a loop body, another function or a function's exit. The PR body lists each
such program with split evidence: each part alone agrees with the compiler
on the PR, and the program without the fixed part disagrees with the
compiler in the same way on `main` and on the PR. It names the open issue
that tracks the order. The same limits hold: never a run that becomes a
rejection, or the reverse, and never a suite program. The human ruled this
on 2026-11-22 (#247, #260).

Rejected: allowing #247 and #260 alone, and holding both until #96 part 4.

When the program without the fixed part agrees with the compiler, the PR
may put a stand-in in the fixed part's place instead. A stand-in is one
statement that, alone, gives the same result on `main`, on the PR and on
the compiler as the fixed part gives alone on the PR, such as
`var sy: Int = [1, 2]` for `noMatchingInit`. It may keep a declaration that
the fixed part makes. With the stand-in in place, `main` and the PR give the
PR's result for the program, and the compiler gives its own. The PR body
lists each stand-in with its program. This also covers a program in which
the PR fixes more than one part. The human ruled this on 2026-11-22 (#260).

Rejected: no stand-in, which would leave most of #260's programs out.

For these exceptions, each condition of an `if`/`elif` chain counts as a
statement of its own, as does an `if` nested under `else:`, since
`elif x:` means `else:` followed by `if x:`. A program whose fixed part and
other part sit in different conditions of one chain may therefore be listed
with split evidence, each condition alone. The human ruled this on
2026-11-23 (#279).

Rejected: counting only an `if` nested under `else:`, and counting the
whole chain as one statement.

### Review depth

`REVIEW.md` at the root lists the high-stakes paths. Any PR that touches one
rates at least `high` for merge risk, and so gets the deep, multi-agent
review. The human chose the list on 2026-11-18 (#63): the core syntax, the
checker, the elaborator, the interpreter and the parser, plus the files that
decide what a pass means: the conformance runner, `known.json`,
`diagnostics.json`, the trusted-declaration and axiom checks, the lakefile,
the rulesets and the pre-commit configuration. On 2026-12-05 (#578) the
soundness statement files and the generated-program tests joined it
([proof trust](lean-model-trust.md)), and on 2026-12-16 `behind.json` and its
check, which follow from the ruling on #1427. Before the list existed, every
PR rated low, and the quick reviews missed soundness regressions that the
deep reviews later found (#91, #92, #94).

Rejected: only the four semantic directories, which would have given parser
changes and changes to what counts as agreement a quick review. Also rejected:
every model, build, toolchain and conformance file, which would have sent
docs-only PRs and recorded results to the deep review. `Driver/` and the build
scripts are left out.

## File-size budget

Every text file is at most 20,000 bytes, so any agent can read any file whole
in one pass (ADR-2026-11-15-1901). The `file-size-budget` hook enforces it on
commit and in CI. A file that would exceed it is split by responsibility into
focused sibling files. Only generated or vendored files are excluded, through
the hook's `exclude` pattern; `docs/adrs/INDEX.md` is one.

Rejected: jsse's ratchet that lets an oversized file stay while it does not
grow. This repository starts with no oversized file.

## ADRs

ADRs are named by their UTC timestamp, carry a tier and an area, and are
listed in a generated index (ADR-2026-11-15-1902). The areas are
`semantics`, `lean-model`, `conformance`, `spec` and `process`, each with a
page here. An ADR is written only for a direction decision that binds more
than one module, is edited in place when the decision changes, and is deleted
with a row in `docs/adrs/removed/AREA.json`. `docs/adrs/README.md` has the rules and the
template.

Rejected: immutable ADRs with `superseded by` chains, which in funk grew
chains no one read.

A page to which most PRs of an epic add a paragraph keeps one file per
result under `docs/decisions/PAGE/`, and the page keeps an index, written
by hand in reading order (ADR-2026-12-04-1122). The soundness page was the
first (#525). The human ruled this on 2026-12-04, with the ADR. Rejected:
an index generated from the files, which would order the results by file
name.
