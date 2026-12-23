# mojo-grimoire

mojo-grimoire is an executable, proof-carrying semantics of Mojo in Lean 4,
whose fidelity is established by differential testing against the open-source
Mojo compiler. GitHub repo: **`pmatos/mojo-grimoire`**. Use this owner/repo
for every `gh` and GitHub MCP call.

## How this project is built

A human guides; agents build. The human sets the direction: the roadmap, the
scope of v1 and the calls only they can make. Agents do the rest: design,
implementation, proofs, tests, docs, ADRs, reviews and PRs. Leave everything
so that the next agent, starting cold, can continue from the repository alone.

A complete model comes first (ADR-2026-12-13-1320). Until gate GM, a
complete v1 model, pick work that adds the language the model lacks or
widens conformance, before anything else. The soundness proofs resumed on
2026-12-23, beside that work and never in its way: they live in `proofs/`,
build only nightly, and are repaired in PRs of their own, the easiest
first (ADR-2026-12-13-1321).

## Direction questions and standing rules

- An unanswered direction question waits. Record it in a `human-ready` issue.
  Never choose an answer because a timeout expires or the human is
  unavailable. Continue work that does not depend on the answer.
- Routine implementation choices, such as naming and test details, may
  proceed within the ticket's scope and must be recorded.
- Ask the human before introducing new tooling or checking machinery,
  including hooks and verifiers, before adding a Lean dependency, and before
  changing the roadmap.

ADR-2026-11-15-1904 records these rules.

Never file an issue on a Modular or Mojo repository, such as
`modular/modular`. Draft the report in the bug's record in
`docs/conformance/compiler-bugs/` (`upstream.draft_text`), never in an
issue; a bug that the human ruled a draft only, with no decision-log
entry, such as a hang, gets a record too. Issue #177 is the index of unfiled drafts. Its list is kept by hand,
with no script: the agent whose PR adds a draft, or records that the
human filed one, edits #177's body as part of that work, once the PR has
merged, naming Modular issues only in code spans. A ticket opened for a
draft is closed with a link to its record.
The human reviews each draft and files it. Modular's `AI_TOOL_POLICY.md`
requires a human in the loop and an `Assisted-by: AI` label on AI-assisted
issues. The human ruled on 2026-11-18 that no agent files, and on
2026-12-10 where drafts live
([conformance.md](docs/decisions/conformance.md#upstream-reports)).

## Impossible is nothing

That is our mantra. We are ambitious: we do not shy away from large amounts of
work, and we set out to achieve what looks impossible. In practice:

- Ambition means completing the agreed scope. Finish everything the ticket
  asks for. File additional work separately and obtain the human's ruling
  before widening the ticket.
- Size is never a reason to cut scope. Never call a task "too large", and never
  take "the simple road" when it gives up part of the goal.
- Large work gets a plan, not a smaller target. Break it into issues and a
  sequence of reviewable PRs, then deliver all of them.
- No stubs, placeholder implementations or "out of scope for now" to make work
  look finished. Anything left is tracked: a disagreement with the compiler
  as a probe of its feature (below), other work in an issue that says what
  remains.
- A real blocker is a contradiction in the spec, a missing direction call, or
  a technical limit you have evidence for. Name it, with what would unblock
  it. Effort is never a blocker.
- Ambition does not relax rigour: every change still passes every check below.

## Where we are going: roadmap, decisions, ADRs

| Document | Path | Answers |
| -------- | ---- | ------- |
| Roadmap | [`docs/roadmap.md`](docs/roadmap.md), the human's original plan; [`docs/decisions/process.md`](docs/decisions/process.md) records where we depart from it | What we build next, and in what order |
| Decision pages | [`docs/decisions/`](docs/decisions/) | What holds today, per area |
| ADRs | [`docs/adrs/`](docs/adrs/) | What we decided, and why |
| Decision log | [`docs/conformance/decision-log.md`](docs/conformance/decision-log.md) | Where the model departs from the compiler, and why |

- An agent starting cold reads the decision pages first. When a page and an
  ADR disagree, the page wins, and the ADR is fixed or deleted.
- If your work would contradict any of them, surface the conflict explicitly.
  Never override one silently.

## The two rules of the model

- **The compiler is the reference.** Mojo has no written specification. The
  open-source compiler at the pinned version (the nightly
  1.4.0.dev2026121305 today, installed by `scripts/install-mojo.sh`) is the
  reference, and the model follows it. When they disagree, fix the model; the PR that
  fixes it says what changed. The model departs from the compiler only where
  the compiler has a bug, and then it does exactly what the fixed compiler
  would do. There is no third option: the model never invents a behaviour
  that no fixed compiler would have, and a ruling never offers one. Back the
  fixed behaviour with evidence, such as the Mojo docs, the compiler's own
  rule for a related case or a nightly. Each departure has an entry in the
  decision log. A ruling is provisional until the human has discussed it
  with Modular; if that changes the semantics, the model follows
  (ADR-2026-11-15-1907). The one exception is a use, through an address, of
  memory whose value has gone: the compiler's result is not defined, and the
  model stops with an error of its own (ADR-2026-12-23-0624).
- **The project is independent.** The Isabelle formalisation
  `utting/mojo-semantics` is a reference point only. Never import, vendor,
  translate or generate code from it, and never copy its test programs or
  expected outputs (ADR-2026-11-15-1908).

## The rule loop

Work on the model is a feature and its rule, never one program. Write the
expected rule, probe it in `tests/sweep/FEATURE/`, record the probes on
the compiler, state the rule that explains them all, implement that rule
once, then test it with the probes and generated programs. A disagreement
found anywhere, a review included, becomes a recorded probe of the feature
whose rule it breaks and a line in that feature's issue, never an issue of
its own; a review judges only what its PR changes. Fix the rule, never one
case ([process-rule-loop.md](docs/decisions/process-rule-loop.md),
ADR-2026-12-17-0750).

## ADRs

Write an ADR in `docs/adrs/` only for a direction decision that binds more
than one module. Its form is Decision, Why and Rejected alternatives, in about
300 words, named by the UTC minute it was written. A proof's internal
structure, a choice the next PR of the same ticket may revise, and detail
that only one module needs go in that module's doc comment or on the area
page. An ADR is edited in place when its decision changes; a deleted ADR gets
a row in `docs/adrs/removed/AREA.json`. A PR that adds or changes an ADR
updates its area page in the same PR and regenerates the index with
`python3 scripts/adr_index.py --write`. Naming, rules and template:
[`docs/adrs/README.md`](docs/adrs/README.md) (ADR-2026-11-15-1902).

## Every change goes through a PR

Two rulesets on `main` ([`.github/rulesets/`](.github/rulesets/)) block
direct pushes, force pushes and deletion for everyone, the human included,
and let only Mergify move `main`. Every commit reaches `main` as the squash
merge, by Mergify's queue, of a PR whose required checks, `pre-commit` and
`PR title`, are green on the latest `main` (ADR-2026-11-15-1900).

1. Branch from an up-to-date `main`. Never commit on `main`.
2. Write commit messages as Conventional Commits; the `commit-msg` hook checks.
3. Open the PR as a draft (`gh pr create --draft`), with a title that is a
   Conventional Commit header: squash merging makes it the commit message on
   `main`. Body: what changed and why, `Closes #N`, or `Part of #N` for one
   PR of several ([process.md](docs/decisions/process.md#one-issue-several-prs)).
4. Mark it ready (`gh pr ready <N>`) as soon as its review is done and its
   own checks pass: the agent that reviewed it does this, and never leaves
   a reviewed PR as a draft for someone else to promote. Never mark it
   ready within seconds of a push: Mergify may go on seeing a draft and
   never queue it. If its check `Mergify Merge Queue` still waits for
   `-draft` on a ready PR, undo ready and mark it ready again. Mergify
   queues every ready PR opened as `pmatos`, merges `main` into it, waits
   for its checks and squash-merges it (`.mergify.yml`), except a PR that
   changes the pinned statements or what checks them, which stays a draft
   for the human to queue (see "The Lean code"). Fetch before
   pushing to a queued PR: the update is a commit on the branch. A ready PR
   re-enters the queue after every push, so make it a draft again
   (`gh pr ready --undo <N>`) before pushing work that still needs review.
   Queue a PR from Dependabot, a fork or anyone else by hand after review,
   with `mergify queue add <N>`, only while its head is the reviewed commit;
   after a push, review and queue it again.
5. Mergify can merge independent Markdown edits on the paths in
   `.mergify.yml` by pushing a merge of `main` to an eligible ready PR.
   If the `Conflicts` workflow labels a PR `conflicts-with-main`, fetch
   first. If the current head still conflicts, merge `main` into the PR.
   Never resolve a conflict in `docs/adrs/INDEX.md` by hand. Resolve the
   rest, then run `python3 scripts/adr_index.py --write`. Push a resolution
   that writes no new code as it is. A resolution that writes new code is new work: make the PR a
   draft before you push it, review it, say in a PR comment what it changed,
   then mark it ready again. Never merge red, and never merge outside the
   queue.

Format: `type(scope)!: summary`. Types: `feat`, `fix`, `perf`, `refactor`,
`docs`, `test`, `build`, `ci`, `chore`, `style`, `revert`. Write the summary
in the imperative mood, lower case, no full stop, under 72 characters.

## Several agents at once

Several agents work on this repository at the same time, and the merge queue
lands PRs more slowly than they can write them. A PR that waits drifts into
conflicts, so ([several agents](docs/decisions/process-agents.md#several-agents-at-once)):

- **Claim an issue before you start.** Skip an issue labelled `in-progress`,
  `sym:claimed` or `sym:running`, or one that an open PR names, by a closing
  keyword, `Part of #N` or its number in the branch name. When you start,
  add `in-progress` and take off `agent-ready`. If you stop without a PR,
  take off `in-progress` and put `agent-ready` back.
- **PRs whose Lean conflicts merge in the order they were opened.** Several
  agents may write any module of `lean/` at once, and any number of PRs may
  change the same one. Open a draft as soon as your change is finished, also
  when it conflicts: its number is its place. Before you mark it ready,
  commit and run this; it prints the Lean files in which each open PR
  conflicts with yours:

  ```sh
  repo=repos/pmatos/mojo-grimoire/pulls
  for n in $(gh api "$repo?state=open&base=main&per_page=100" --jq \
      '.[] | select(.head.ref | startswith("mergify/") | not) | .number'); do
    git fetch -q origin "refs/pull/$n/head" && echo "#$n" &&
      git merge-tree --write-tree --name-only --no-messages HEAD FETCH_HEAD |
        grep '^lean/'
  done
  ```

  If it prints a file for a PR with a lower number, stay a draft and name
  that PR in your body. When it merges, merge `main` and check again. PRs
  with higher numbers wait for yours. A draft with no push for a day loses
  its place. Conflicts elsewhere, such as in pins, do not hold you back.
  Label your PR `fast-track` once conflicts have put it out of the queue
  twice.
- **Finished features that conflict may land as one PR.** One agent joins
  three to five of them ([groups](docs/decisions/process-agents.md#groups-of-features)).
  Don't push to a PR in a group: it stays a draft and closes once the group
  is on `main`.
- **Keep few PRs open.** With four of your PRs open and unmerged, or more
  than fifteen ready PRs waiting in the queue, start no new issue: fix
  conflicts and queue failures first.
- **Fix your own conflicts at once.** When your PR gets
  `conflicts-with-main`, resolve it under step 5 above before other work.

## Hooks and checks

Run `./scripts/ensure-hooks.sh` before anything else in a clone. Claude's
`SessionStart` hook runs it, and a `PreToolUse` gate blocks edits and shell
commands until it succeeds. Start agents in another worktree with
`./scripts/agent-session.sh --worktree <path> <agent-command> [args...]`.

- Prerequisites: `pre-commit` (`uv tool install pre-commit`) and `elan`.
- In a cloud session on the human's environment "mojo-grimoire (Mojo +
  Lean)", its setup script installs elan, the Lean toolchain and the pinned
  Mojo of the checked-out commit. The wrapper is `/opt/mojo-ref/mojo`, also
  in `$MOJO`: record, probe and run `differ` there with `--mojo "$MOJO"`.
  If `$MOJO` does not run, install it with `scripts/install-mojo.sh
  /opt/mojo-ref`. A first `scripts/build-lean.sh` there takes about 20
  minutes.
- Never bypass checks: no `--no-verify`, no `SKIP=`, no overridden
  `core.hooksPath`. If hooks cannot install or run, report why and do not
  commit until the environment is fixed.
- Before pushing, run the smoke test,
  `pre-commit run --all-files --hook-stage pre-push`. Commits and the smoke
  test run the fast hooks. CI runs `lean-build` and `conformance` on PRs
  and in the merge queue, and runs `spec` in the queue. The nightly
  `proofs.yml` runs `proofs`, which builds `proofs/`. Run a slow hook locally when needed with
  `pre-commit run ID --all-files --hook-stage manual`. See
  [local hooks](docs/decisions/process-ci.md#hooks-locally).
- Every check lives in `.pre-commit-config.yaml`. Add new checks there, not in
  a workflow, and give each new hook a step in one job of
  `.github/workflows/ci.yml`: the `ci-hooks` hook fails until it has one
  (ADR-2026-11-15-1903).

## The Lean code

- No `sorry`, `admit`, stub definitions or placeholder proofs, on any
  branch, WIP branches included, and in tests and `example` declarations
  too. If a proof does not close, leave the theorem out and record what is
  left in its issue.
- Never declare an `axiom`. A result that rests on something unproved
  takes it as a hypothesis in its statement.
- A result is claimed, in a PR, an issue or the docs, only as a `theorem`.
  A `#guard` is a test.
- Never make a test under `lean/MojoGrimoireTest/Gen/` check fewer
  programs or fewer constructs, or a program of `tests/conformance/` stop
  being accepted, to let a soundness proof through: they keep the soundness
  theorems from being vacuous.
- Declare no `notation`, `syntax`, `macro` or `elab` in
  `lean/MojoGrimoire/Soundness/Statement.lean`,
  `proofs/MojoGrimoireProofs/Soundness/Source.lean` or
  `lean/MojoGrimoire/Core/Source.lean`.
- A change to `lean/` never edits `proofs/`, and never waits for it
  (ADR-2026-12-13-1321). `proofs/` holds the proofs that hold against
  today's model, and `proofs-broken/`, which no build reads, holds the
  others. The nightly `proofs.yml` fails when a change to the model breaks
  one more; a PR of its own then repairs it or moves it to
  [`proofs-broken/`](proofs-broken/README.md). No module of `lean/`
  imports `proofs/`.
- Until the main soundness theorems hold again, CI runs no pinned-statement
  check and no fragment widens. The other rules for pinned statements hold,
  though no check enforces them
  ([proof trust](docs/decisions/lean-model-trust.md#pinned-statements),
  ADR-2026-12-05-0915, ADR-2026-12-07-1250): a PR that changes only the
  manifest in `docs/pinned-statements/`, which the human approves and
  queues, lands before the Lean that changes a pinned statement. An
  approval given in chat does not replace that PR. Mergify leaves a PR
  that changes the manifest, its check or the build config for the human
  to queue: leave such a PR a draft, and never post `@mergifyio queue` or
  any other Mergify command on it.
- Build `lean/` only with `scripts/build-lean.sh`, `proofs/` only with
  `scripts/build-proofs.sh` and the spec only with `scripts/build-spec.sh`;
  they apply the guards that keep Lake's git calls and CI tokens away from
  this repository (ADR-2026-11-15-1905).
- Resolve every build warning. Proofs may use only Lean's standard axioms
  (`propext`, `Classical.choice` and `Quot.sound`), so native evaluation
  (`native_decide`, `decide +native`, `bv_decide` past its preprocessing)
  is rejected (#544).
- The build rejects `unsafe`, `partial`, `implemented_by`, `extern`,
  `init` (`initialize` included), an `_unsafe_rec` that is not `partial`,
  and direct use, theorems included, of `runST`, `runEST`, `Void`,
  `Void.mk`, `Void.nonemptyType`, `ST.Out`, `EST.Out` or `ST.Prim`, or of
  a private declaration of Lean that uses them.
- The build replays every safe declaration into a fresh kernel with
  `leanchecker --fresh` (#545), so a declaration added without the kernel
  checking it, such as under `debug.skipKernelTC`, fails it.
  The sole exception permits `T.ctorIdx` implemented by the `unsafe`
  `T.ctorIdx._impl` in the exact shape Lean generates for a type with two or
  more constructors. Both declarations must pass every other check
  (ADR-2026-11-15-1906).
- No Lean file lists the modules of `MojoGrimoire`, `MojoGrimoireTest` or
  `MojoGrimoireGen`: each builds every module under its directory, and the
  axiom check imports a list that Lake generates. A new module there needs
  only its file, plus, under `MojoGrimoire/`, its spec section in the
  chapter of its area. `MojoGrimoireSuite` and `MojoGrimoireCli` are one
  module each: import a new module from their root.
- Every module ships with its spec section in the same PR: a readable
  document under `docs/spec/MojoSpec/`, pinned to the Lean
  ([`docs/spec/README.md`](docs/spec/README.md), ADR-2026-11-15-2030). A
  module that only implements the model, such as the parser's monad or the
  driver, has no section and is listed in
  `MojoSpecSite.implementationModules` instead.
- The spec documents the language, not the software. Its prose never
  mentions the compiler, the parser, the checker, the interpreter or the
  driver, except in the introduction's reference version and in Appendix A,
  "Gaps and divergences"
  ([the rules of its prose](docs/decisions/spec.md#the-spec-documents-the-language)).
- A PR that fixes or files a conformance gap, or adds a decision-log entry,
  updates its entry in Appendix A in the same PR: one Markdown file per
  entry, under the directory of its chapter
  ([Appendix A](docs/decisions/spec.md#appendix-a)).

## File-size budget

Every text file is at most **20,000 bytes**, so any agent can read any file
whole in one pass (ADR-2026-11-15-1901). When a file would exceed it, split by
responsibility into focused sibling files or modules, and update imports and
links. Never minify or shorten names to fit.

## Working safely

- Kill processes only by a PID you recorded; never `pkill -9 <pattern>`.
- Give long builds and test runs an explicit timeout up front.
- Clear stale build caches before declaring that a repro still fails.

## Agent skills

- **Issue tracker:** GitHub issues on `pmatos/mojo-grimoire`, via `gh`. See
  [`docs/agents/issue-tracker.md`](docs/agents/issue-tracker.md).
- **Triage labels:** `needs-triage`, `needs-info`, `agent-ready`, `human-ready`,
  `wontfix`. See [`docs/agents/triage-labels.md`](docs/agents/triage-labels.md).
- **Domain docs:** `CONTEXT.md` (glossary, created lazily) and `docs/adrs/`. See
  [`docs/agents/domain.md`](docs/agents/domain.md).
