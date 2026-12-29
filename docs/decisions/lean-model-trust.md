# Current decisions: lean-model, proof trust

This page continues [`lean-model.md`](lean-model.md). It says what the
Lean proofs may rest on, against the failures of agents that write proofs
under pressure: a `sorry` left behind, an axiom that closes a goal, native
evaluation when `decide` times out, a weakened statement, or compiled code
that differs from the code that was proved. The human ruled each rule here
on 2026-12-05 (#578), after the audit and proposal of #565.

The build already enforces most of it: `#check_axioms`, `lake build
--wfail` and `leanchecker --fresh`, as
[What the Lean code may not do](lean-model.md#what-the-lean-code-may-not-do)
says (ADR-2026-11-15-1906).

## The proofs build at night

Since 2026-12-13 the proofs live in `proofs/` and build only nightly
(ADR-2026-12-13-1321). The rules of this page bind the proofs whenever
they are worked on. The main soundness theorems hold again since #2431,
and CI checks the pinned statements [every night](#every-night), not on
pull requests. The audit below covers both packages. The independent
kernels cover only `lean/`, which no longer holds the soundness proofs;
`proofs/` has its own axiom check and `leanchecker --fresh` in
`scripts/build-proofs.sh`.

## The audit

`scripts/proof_trust_audit.lean` reports, with `Lean.collectAxioms`, the
axioms of every declaration of `lean/` and `proofs/`, those that depend on
`sorryAx` or on an axiom of native evaluation, the declarations that are
`unsafe`, `partial`, `implemented_by` or `extern`, and the axioms of the
headline results, the theorems in the first item of [pinned
statements](#pinned-statements). It enforces nothing; `#check_axioms` does.
Run it from `proofs/` after `scripts/build-lean.sh` and
`scripts/build-proofs.sh`:

```sh
lake env lean ../scripts/proof_trust_audit.lean
```

It imports the generated module lists of both packages, since that of
`proofs/` leaves out the modules of `lean/` that no proof uses. While
`proofs/` does not build, the script's doc comment says how to audit `lean/`
alone.

It lies outside both packages, so their axiom checks, which fail on a
`.lean` file of the package that they do not import, leave it alone. A PR
that bumps the Lean toolchain runs it and puts its summary in the PR body,
since a bump can change the trusted base: Lean 4.36 brought the `ctorIdx`
exception and replaced `Lean.ofReduceBool` with an axiom of its own for each
use of native evaluation, `D._native.native_decide.ax_…`.

On `main` at 8644c4f40 (2026-12-27) it found 25,439 theorems, 12,946 of them
in `proofs/`, and 57,806 definitions, all on Lean's three standard axioms;
no `sorry`, no axiom and no native evaluation; and as `unsafe` or `partial`
only what Lean generates, 2,012 `f._unsafe_rec` and 195 `ctorIdx` pairs.

## `sorry` on every branch

No branch may hold a `sorry` or `admit`, WIP branches included. Track an
unfinished proof obligation in its issue. The `lean-build` hook builds with
`--wfail` in CI and when run locally on the manual hook stage
([local hooks](process-ci.md#hooks-locally)).

Rejected: allowing `sorry` on draft branches whose CI is red. That is the
route by which a leftover `sorry` reaches a PR.

## Native evaluation

Banned (#544), and caught by the whitelist of three axioms whatever the
axiom of native evaluation is called. Rejected: a quarantine module with a
whitelist of its own, which nothing would use. Lifting the ban needs the
human's ruling and an edit to ADR-2026-11-15-1906.

## No keyword bans

The build bans declarations by what they are, not by keyword, which also
catches code that a macro writes. Rejected: the keyword lists of Lean
contest sites (`macro`, `syntax`, `notation`, `elab`, `attribute`,
`run_cmd`, `#`-commands, ...). The project needs what they forbid: its
`#guard` and `#guard_msgs` tests, the `run_cmd`, `syntax` and `elab_rules`
of the axiom check and its guard tests, tactic macros such as
`below_bound`, and the `partial` and `initialize` code of the spec site,
`docs/spec/MojoSpecSite`, which is outside the model.

The one stricter rule is for readers: a module that declares a definition
that a soundness statement rests on (`Soundness/Statement.lean`,
`Soundness/Source.lean`, `Core/Source.lean`) declares no `notation`,
`syntax`, `macro` or `elab`. It is a rule for agents, not a check: a
fingerprint hashes elaborated terms, so custom syntax cannot hide a change
from it, only from a reader.

## Assumptions

`lean/` declares no axiom, and the whitelist stays at Lean's three. A
result that rests on something unproved takes it as a hypothesis in its
statement, as `SoundOnSource` takes its fragment and the call lemmas take
`SafeCalls`. The model's agreement with the compiler is an empirical claim
that no axiom can state; the conformance suite and the fuzzer test it.

Rejected: named axioms in one `Assumptions.lean`, added to the whitelist.
Nothing needs one, and each would be a claim nobody checked.

## Tests are not proofs, and soundness must not be vacuous

A `#guard` runs compiled code, not the kernel. A result claimed in a PR, an
issue, a decision page or the spec is a `theorem`.

A soundness theorem about a checker that rejects every program is true and
says nothing. The conformance suite, where programs that the compiler
accepts must be accepted, and the tests of `lean/MojoGrimoireTest/Gen/`,
which check that generated programs are in the soundness fragment and
accepted, keep the theorems from being vacuous. A PR that makes the
checker accept fewer programs never makes those tests check fewer programs
or fewer constructs.

## Pinned statements

The statements of the headline results, and the definitions those
statements rest on, change only through a PR that changes nothing but
their manifest, the files of `docs/pinned-statements/`, and that the human
approves and queues before the Lean changes (ADR-2026-12-05-0915). It pins:

- the theorems `soundScalarMain`, `soundScalarFunctions`,
  `soundListFunctions`, `soundListFunctionsV2`, `soundStructFunctions`, `soundStructFunctionsV1`,
  `soundEmptyMain`, `soundOnSource_iff`, `run_of_accepted`, `SoundOn.run`, `stripProgram_elaborateSource` and
  `checkElaborated_of_fixed`;
- the statement: `Allowed`, `SoundOn`, `SoundOnSource`, `SourceSoundness`;
- the conditions of the main theorems: `SourceShape`, `PlainStructs` and the
  definitions of `proofs/` that they use;
- the fragments: `ScalarMain`, `ScalarFunctions`, `scalarFun`,
  `scalarParam`, `scalarBlock`, `scalarStmt`, `scalarExpr`, `scalarArgs`,
  and `ListFunctions`, the alias of `ListFunctions.v2`, the definitions
  under that name and `ListFunctions.v2.contains`, and the definitions
  of its first version, `listFun`, `listStmt`, `listBlock`, `listInit`,
  `listNames`, `listNamesBlock`, `avoids` and `avoidsList`, and
  `StructFunctions`, the alias of `StructFunctions.v1`, the original
  and widened grammar definitions and `StructFunctions.v1.contains`;
- the source domain of `Core/Source.lean`: `SourceProgram`,
  `Program.IsSource`, `Stmt.IsSource` and the `sourceSyntax` functions;
- `Outcome`, `RunError` and `maxDepth`, the default depth: a depth of zero
  would make every run end in `outOfFuel`, which `Allowed` permits;
- every definition of the model that a pinned declaration refers to,
  such as `isTempName`, `Name.isStructName` and the `strip*` functions,
  except those listed as `unpinned`.

A fingerprint covers a definition that a declaration calls only by name,
so the check follows the references of each pinned declaration (a
theorem's statement; any other declaration's type and body), and fails on
a definition of the model among them that is neither pinned nor listed as
`unpinned`. Generated declarations, instances and projections are left
out. The `unpinned` list holds the executable definitions the statements
quantify over, `checkProgram`, `checkElaborated`, `elaborateSource`,
`elabProgram`, `elabStruct`, `runMain` and `run`: the conformance suite
judges them, and pinning them would need the human's approval for every
model fix.
Adding a name to it is a statement change.

A new headline result joins the manifest in the PR that proves it, with
its current statement only.

A statement is a fingerprint, a hash of Lean's terms (a theorem's
statement; a definition's type and body, with the helpers that Lean
compiles it to; an inductive type's constructors), with its text: a
theorem's statement as Lean prints it, any other declaration's source,
compared without comments and layout. The spec's pins hash a definition's
source text alone (ADR-2026-11-15-2030). Each pinned
declaration lists the statements it may have.
`scripts/check-pinned-statements.sh`, run by hand, builds `proofs/` and
runs the base commit's copies of `scripts/check_pinned_statements.py` and
`scripts/pinned_statements.lean`, so that a PR that edits them is judged by
the old ones. During a merge, the base is taken from the commit being
merged in. It fails when:

- a declaration that the base's manifest pins is gone, or has a statement,
  fingerprint and text together, that the base's manifest does not list:
  the text the human approved is tied to its fingerprint;
- a declaration that the manifest pins has a statement that its entry does
  not list;
- a declaration pinned for the first time lists any statement but its
  current one;
- a pinned declaration refers to a definition that is neither pinned nor
  unpinned;
- a change that adds a statement, unpins a declaration or adds a name to
  `unpinned` changes any other file.

To change a pinned statement: on the branch that changes it, run
`scripts/check-pinned-statements.sh --add NAME`, which adds its current
statement; move that manifest change alone to a draft PR whose body says
why; the human approves and queues it; land the Lean once it is on `main`,
and remove the old statement in the same PR. A change to the text alone,
such as a reformatted definition, takes the same path.

Remove the old statement by hand: delete its object, fingerprint and
source, from the declaration's list in its file of
`docs/pinned-statements/`, keep the JSON valid, and run
`scripts/check-pinned-statements.sh`, which must pass. The PR removes
only the statements that its own Lean replaces. `--prune` drops every
statement that is not current, among them statements the human approved
for PRs that have not landed yet, so never run it while one is pending.
The human ruled this on 2026-12-10. A
[Lean version bump](#lean-version-bumps) carries pending statements over.

Widening a fragment is a statement change too, and takes the path of
[widening a fragment](#widening-a-fragment).

### Every night

`scripts/build-proofs.sh`, which `proofs.yml` runs every night on `main`,
ends with `check_pinned_statements.py --approved`. It fails when a
declaration pinned in a file `Soundness*.json` is gone, or its text is none
that its entry lists: the main theorems, their conditions, their fragments
and `Allowed`. No PR waits for it. The human ruled this on 2026-12-27.

It compares texts only, since a fingerprint also changes when the model's
syntax grows. It leaves out the files of the model's own areas, such as
`Core.json`: those definitions change with the features, and 16 of their 38
no longer read as pinned on 2026-12-27.

Rejected: the full check on each PR. The list would need a refresh first,
and a feature that changes a pinned definition would wait for the human.

### Widening a fragment

A soundness fragment keeps one name, and so does its theorem; a widening
changes what the name covers. The human approves each widening without
reading Lean, from what the PR that changes the manifest shows
(ADR-2026-12-07-1250). The human ruled this on 2026-12-07 (#612).

A widening of the pinned fragment `F` takes three PRs:

1. A Lean PR defines the wider fragment as `F.vN`, for the `N`th
   widening of `F`, and puts every definition that it changes under a
   new name, such as `F.vN.stmt`: a widening never changes another
   pinned definition. It proves
   `theorem F.vN.contains : ∀ prog, F prog → F.vN prog`, against `F` as
   approved; registers `F.vN` in
   `lean/MojoGrimoireTest/Soundness/Fragments.lean`; and adds the
   examples of step 2 to the fragment's tests, newly covered by `F.vN`
   but not by `F`, or covered by neither. It pins `F.vN`, its new
   definitions and `F.vN.contains` with their current statements, as
   any new result is pinned. The proof that `F.vN` is sound may land
   here or in later PRs.
2. A PR that changes only the manifest adds to `F` the statement of the
   alias, `def F : Program → Prop := F.vN`. Its body follows
   `.github/PULL_REQUEST_TEMPLATE/pinned-statements.md`:
   - one plain sentence on what `F` now covers;
   - two or three small Mojo programs that `F.vN` newly covers, and one
     that it still excludes;
   - the theorem `F.vN.contains`, on `main`, which says that every
     program `F` covers stays covered;
   - the number of conformance programs that `F` covers and that `F.vN`
     covers, from `scripts/fragment_counts.lean`: those that parse, are
     in the fragment and are accepted.
   The human approves and queues it.
3. A Lean PR makes `F` the alias, proves `F`'s theorem from that of
   `F.vN`, and removes by hand only the old statement of `F`, as for any
   [statement change](#pinned-statements). `F.vN.contains`
   stays, now true of the alias by definition. This may be the first PR
   of the next widening.

A widening covers one feature that the human would name, such as
"structs with list fields", and not one proof step: the steps of a
feature prove lemmas about `F.vN` before step 3, and the fragment changes
once. A fragment's issue plans its widenings by feature.

The `pinned-pr-body` hook, which `.github/workflows/pr-body.yml` runs on
every PR, fails a PR that adds a statement to the manifest, removes a
pinned declaration or adds a name to `unpinned`, when its body lacks a
section of the template. When the new statement of `F` names `F.vN`, it
also fails unless the base pins `F.vN` and `F.vN.contains`, and the body
names that theorem, shows at least two Mojo programs newly covered and
one excluded, and gives both counts. A change that covers the same
programs, such as a Lean version bump, says "No change in coverage" in
its first section instead of examples and counts.

Rejected: proving that `F` only grows in the PR after the switch, against
a copy of the old definitions. Only a check of its own could show that
the copy is the definition the human approved.

### Who approves

Agents work under the human's GitHub account, so neither a review nor
the PR's author can show that the human approved it. Mergify, which reads
its rules from `main` (`.mergify.yml`), does not queue by itself a PR that
changes the manifest or what checks it: the check's scripts, the one that
checks the PR's body (`scripts/check_pinned_pr_body.py`) included,
`scripts/build-lean.sh`, `scripts/ci-install.sh`, `.pre-commit-config.yaml`,
`.github/`, `.mergify.yml`, `lean-toolchain`, the lakefile and
`lake-manifest.json`. The human queues such a PR with `@mergifyio queue`.
An agent leaves it a draft, never marks it ready and never posts that
comment. The human ruled this on 2026-12-07.

This stops an agent that follows the rules from landing a weaker statement
by accident, or from changing how its own PR is judged. It cannot stop
one that breaks them on purpose: it could post the comment, and Lean code
that runs while a PR builds (the lakefile, a macro, an `#eval`) can tamper
with any check on the same machine. The reviewer stops a PR that does
either.

Rejected: a `pull_request_target` workflow that runs the check from
`main`. It cannot stop the tampering above either, and it would build PR
code with access to the cache that `main` uses.

### Lean version bumps

A new Lean may print a theorem's statement differently, and changes every
hash, so a bump changes every pinned statement. The base's copy of
`pinned_statements.lean` runs under the PR's toolchain, so a bump that
breaks an API it uses breaks the check, and `--add` with it. A bump takes
up to three PRs, each queued by the human: one that makes
`pinned_statements.lean` compile on both versions, if it does not; one
that changes only the manifest, adding each statement as the new version
gives it (made on the bump's branch with `--add`); then the bump, which
drops the old statements: with `--prune` only when no approved statement
is pending, and by hand otherwise.

An approved statement is pending while its Lean has not landed, such as
the alias that a widening's second PR approves, before the switch lands.
The bump carries it over: it keeps the approved text and recomputes the
fingerprint under the new Lean, so the human is not asked again. The
manifest does not mark which entries are pending and which are superseded
but never pruned, so the bump's author judges each entry that is not
current. For each pending entry:

1. Build its statement in a throwaway copy of the bump's branch, which is
   never pushed: write the declaration as the approved text says, delete
   what no longer compiles, without adding a `sorry`, and run
   `scripts/check-pinned-statements.sh --add NAME` there.
2. The text must come out identical. If it does, the bump's manifest-only
   PR adds the new fingerprint with the approved text, next to the old
   entry, and its body lists every carried-over entry under `### Why`. If
   the new Lean prints the statement differently, even slightly, the human
   approves it again.
3. If the statement cannot be built, for example because its Lean exists
   only on an unmerged branch, keep the entry unchanged and never remove
   it. Its own PR asks the human again when it lands.

While any statement is pending, the bump drops these by hand: the
statements that its own Lean replaces, the old entry of each carried-over
statement and the superseded entries. The human ruled this on 2026-12-11
(#1046).

Rejected: CODEOWNERS on the statement files. The project has one
maintainer, agent PRs are opened as `pmatos`, and GitHub refuses a review
request from a PR's own author, so a required owner review would block
every such PR and an optional one adds no judge (as in #288).

Rejected: Lean's `lake comparator` (formerly the FRO's Comparator). It
judges an untrusted solution against a frozen challenge whose definitions
must be identical in the solution, and here the definitions a statement
quantifies over, `checkProgram`, `elaborateSource` and `runMain`, change in
most PRs: the challenge would be re-cut by the PR it judges.

## Independent kernels

Every night, `.github/workflows/kernels.yml` runs the manual-stage hook
`kernels`, `scripts/check-kernels.sh`, on `main`: after
`scripts/build-lean.sh`, it exports one module that imports every module of
the library `MojoGrimoire`, where every soundness proof lives, and runs
`lake check --paranoid --from-export` on it. Lean's kernel and the five
checkers Lean bundles, `leanchecker-paranoid`, `lean4lean`, `nanoda`,
`con-leche` and `con-ron`, each replay it in a `bwrap` sandbox, and the run
fails on any axiom beyond the three. Pull requests never run it: they guard
against agents, and this guards against a bug in Lean's kernel, which no
agent can steer. The human ruled it nightly on 2026-12-05 (#578).

Rejected: the export of every library, which `lake check` makes by itself.
The tests and the generators import Lean's own libraries, and `nanoda` ran
out of 14 GB of memory on that export even on one thread; on the model's
export it needs under 1 GB. The other libraries hold no soundness proof,
and Lean's kernel replays all of them in every build.

Rejected: running it on each PR. A run took 13 minutes on 4 cores,
including a partial rebuild; all six kernels accepted the model.
