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

## The audit

`scripts/proof_trust_audit.lean` reports, with `Lean.collectAxioms`, the
axioms of every declaration of the package, those that depend on
`sorryAx` or on an axiom of native evaluation, the declarations that are
`unsafe`, `partial`, `implemented_by` or `extern`, and the axioms of the
headline results. It enforces nothing; `#check_axioms` does. Run it from
`lean/` after `scripts/build-lean.sh`:

```sh
lake env lean ../scripts/proof_trust_audit.lean
```

It lies outside `lean/`, so the axiom check, which fails on a `.lean` file
of `lean/` that it does not import, leaves it alone. A PR that bumps the
Lean toolchain runs it and puts its summary in the PR body, since a bump
can change the trusted base: Lean 4.36 brought the `ctorIdx` exception and
replaced `Lean.ofReduceBool` with an axiom of its own for each use of
native evaluation, `D._native.native_decide.ax_…`.

On `main` at 7bfec11 (2026-12-04) it found 4,814 theorems and 7,035
definitions, all on Lean's three standard axioms; no `sorry`, no axiom and
no native evaluation; and as `unsafe` or `partial` only what Lean
generates, 321 `f._unsafe_rec` and 78 `ctorIdx` pairs.

## `sorry` on every branch

No branch may hold a `sorry` or `admit`, WIP branches included. The
`lean-build` hook builds with `--wfail` on every commit that touches
`lean/`, so a `sorry` cannot be committed, and an unfinished proof
obligation is tracked in its issue instead.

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
their manifest, `docs/pinned-statements.json`, and that the human approves
before the Lean changes (ADR-2026-12-05-0915). It pins:

- the theorems `soundScalarMain`, `soundScalarFunctions`,
  `soundEmptyMain`, `soundOnSource_iff`, `run_of_accepted`, `SoundOn.run`,
  `stripProgram_elaborateSource` and `checkElaborated_of_fixed`;
- the statement: `Allowed`, `SoundOn`, `SoundOnSource`, `SourceSoundness`;
- the fragments: `ScalarMain`, `ScalarFunctions`, `scalarFun`,
  `scalarParam`, `scalarBlock`, `scalarStmt`, `scalarExpr`, `scalarArgs`;
- the source domain of `Core/Source.lean`: `SourceProgram`,
  `Program.IsSource`, `Stmt.IsSource` and the `sourceSyntax` functions;
- `Outcome`, `RunError` and `maxDepth`, the default depth: a depth of zero
  would make every run end in `outOfFuel`, which `Allowed` permits.

A new headline result joins it in the PR that proves it.

Each entry lists the fingerprints the declaration may have, the hash that
the spec pins too (a theorem's statement; a definition's type and body;
an inductive type's constructors), each with its text: a theorem's
statement as Lean prints it, any other declaration's source. The
`pinned-statements` hook (`scripts/check-pinned-statements.sh`) builds
`lean/` and runs the base commit's copies of
`scripts/check_pinned_statements.py` and `scripts/pinned_statements.lean`,
so a PR cannot change how it is judged. CI's `lean` job runs it with the
merge's first parent as the base. It fails when:

- a declaration that the base's manifest pins is gone, or has a
  fingerprint that the base's manifest does not allow;
- a declaration that the manifest pins has a fingerprint or text that its
  entry does not hold (doc comments and layout aside);
- a change that allows a new fingerprint, or unpins a declaration, changes
  any other file.

To change a pinned statement: on the branch that changes it, run
`scripts/check-pinned-statements.sh --add NAME`, which adds the current
fingerprint and text; move that manifest change alone to a PR whose body
says why, for the human's approval; land the Lean once it is on `main`,
then drop the old fingerprint. A Lean bump that changes every hash does the
same. `--add` with no name refreshes the texts.

Widening a fragment is a statement change too, so each soundness PR that
widens one takes this path.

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
