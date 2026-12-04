# Current decisions: lean-model

This page says what holds today for how the Lean model is built, checked and
organised.

## The package

`lean/` is one Lake package, pinned to Lean 4.36.0 in `lean/lean-toolchain`,
whose one dependency is Plausible at the tag `v4.36.0`
(ADR-2026-11-15-1905). The human ruled Plausible in on 2026-11-26 (#294),
for the generators of programs and the property tests. The model,
`MojoGrimoire`, imports it nowhere, so the spec renders no part of it. It
has six libraries and an executable:

- `MojoGrimoire`, the model;
- `MojoGrimoireTest`, its tests, whose root imports every module of `lean/`;
- `MojoGrimoireCheck`, which runs the axiom check;
- `MojoGrimoireSuite`, the checks that read the programs of `tests/` from
  the disk: today the printer's round trip (#499). It needs the input
  directory `suitePrograms`, the `.mojo` files under `tests/`, whose text
  Lake traces, so that a new or changed program reruns its one module. The
  `lean-build` hook runs on a change to such a program too.
  `MojoGrimoireTest` imports it and the axiom check names it as a root;
- `MojoGrimoireGen`, the generators of Mojo programs on Plausible (#493):
  today the scalar fragment, `MojoGrimoireGen.Scalar`, and the shrinker,
  `MojoGrimoireGen.Shrink`. A generator is
  deterministic in its seed and its size. `MojoGrimoireTest` imports it
  and the axiom check names it as a root;
- the executable `mojo-grimoire`, whose root is the one module
  `MojoGrimoireCli` (#23). It holds only the top-level `main`, which calls
  `MojoGrimoire.Driver.main`. It is outside `MojoGrimoire` because the spec
  document imports that library and is an executable with its own `main`.
  The axiom check names `MojoGrimoireCli` as a root, so it is checked like
  the rest, and every build links the executable. Its first argument
  `generate` or `shrink` runs the generator's command instead
  ([conformance-generated.md](conformance-generated.md#the-command)): one
  executable, since two top-level `main`s could not both be imported by the
  axiom check;
- `MojoGrimoireCli`, the executable's root module declared as a library too
  (#100). `MojoGrimoireTest` imports it for the axiom check, and Lake builds
  an import first only when a library declares its module. Without this
  target, building `MojoGrimoireTest` alone failed with "unknown module
  prefix 'MojoGrimoireCli'". The human approved this target on 2026-11-18.

## The printer

`MojoGrimoire.Print.Source` writes a program back as Mojo source
(`Program.print`), so that generated programs can be given to the compiler
(#493, #499). The human ruled on 2026-12-03 that the model may hold it; it
implements the model, so the spec does not render it
(`MojoSpecSite.implementationModules`). Its domain is the programs that the
parser gives before inference, `parseRaw`, and on them the parser reads its
text back as the same program. `MojoGrimoireSuite` checks this round trip
on every program of `tests/conformance` and `tests/sweep` that the parser
reads, in every build. Constructs that only elaboration inserts are outside
its domain (`Program.printable`). `mojo-grimoire --print FILE` prints a file
back, to show how the model reads it.

## Property tests on generated programs

`MojoGrimoireTest.Gen.Scalar` checks, in every build, 300 programs of the
scalar fragment generated from the seeds 0 to 299 (#294): each comes back
from its printed text, is in the fragment after inference, is accepted,
is still accepted after elaboration (the statement of #38), never gets
stuck and finishes, and prints what a naive reference evaluator
(`MojoGrimoireTest.Gen.Reference`) prints. The reference evaluator shares
no code with the model's execution: it wraps through Lean's `Int64` and
derives `//` from truncating division. A failure names its seed and prints
its program. Fixed seeds keep CI deterministic; the generator's own run on
other seeds is the fuzzer's job (#493).

`MojoGrimoireTest.Gen.Full` checks 200 programs of the whole subset
(#501) the same way, but against no reference evaluator: each comes back
from its printed text, is accepted, is still accepted after elaboration,
never gets stuck, is defined, and ends by printing its checksum. It also
checks that at least one in
twenty of them uses each construct the generator writes, so that the
generator cannot quietly lose one, and that shrinking one keeps it defined
and makes it smaller.

`MojoGrimoireTest.Gen.Reject` checks the rejected mutations of 40 of
those programs (#503): each reads back from its text and is rejected with
the class it is for. `MojoGrimoireTest.Gen.Variants` checks that the
variants of 40 programs (#504) are defined with their program's outcome.

Rejected: Plausible's `#test` with fresh random seeds in the build, which
would make CI flaky and a failure hard to reproduce.

Rejected: printing the program after inference. Inference rewrites forms
such as `x += 1` and inserts calls of methods that no program writes, so
its result is not a program of the source.

`scripts/build-lean.sh` is the one way to build it. It applies the build's
guards and runs `lake build --wfail`. The roadmap's layers, the core calculus,
the primitive-op layer and the abstract spec, will be namespaces of
`MojoGrimoire` as the phases add them.

Rejected: depending on Mathlib now. Nothing needs it yet, and it can come later
at the same pin with the human's ruling.

## What the Lean code may not do

The build fails on any warning, on a declaration that depends on an axiom other
than Lean's three standard ones or a native-evaluation axiom that holds, on
`unsafe` or `partial` code, and on `implemented_by` or `extern`
(ADR-2026-11-15-1906). It also fails when a `.lean` file of `lean/` is not
imported by `MojoGrimoireTest`'s root. So a new module is imported there in
the same PR.

One exception, ruled by the human on 2026-11-27 (#343): Lean 4.36 generates,
for every inductive type `T` except one of exactly one constructor,
`T.ctorIdx` implemented by the `unsafe` `T.ctorIdx._impl`, which reads the
value's tag with `getObjTagNat`. The check accepts that pair only for a type
of two or more constructors, so an empty type's pair is still rejected, and
only in exactly the generated shape (`isGeneratedCtorIdx` in
`lean/MojoGrimoireTest/Axioms.lean`). Any pair that differs from that shape
is rejected, as `MojoGrimoireTest.AxiomsGuard` shows, and a pair in exactly
that shape is accepted whoever wrote it, since it behaves the same. So "no
declaration is unsafe" and "none is implemented by other code" each have
this one exception, and "the compiled code equals the definitions that the
proofs are about" also assumes that Lean's run-time tag equals the
constructor's index; a proof by native evaluation that uses derived equality
rests on it too.

Rejected: staying on Lean 4.35.0 to avoid the exception, which stops every
Lean update; and `genCtorIdx false`, which breaks `noConfusion`.

Rejected: `#print axioms` lines per theorem, where a missing line passes in
silence.

## How proofs use the checker

A proof reaches a function of the checker only through lemmas that state
what it does, one case at a time, next to the function
(ADR-2026-12-04-1042). `MojoGrimoire/Check/StmtCases.lean` states them for
`checkSimple`: a declaration, an assignment to a variable and a `print`.
Only those lemmas unfold the function, and no source names a matcher that
Lean generates, such as `checkSimple.match_5`: the `no-generated-matchers`
hook rejects `.match_` followed by digits in `lean/`. A proof that needs
the outcome of a `matches` test uses a lemma stated in the test's module,
such as `listLiteral_matches` in `Check/Binary.lean`, whose statement Lean
elaborates to the same matcher. The rule binds new proofs
and proofs that a PR changes anyway; older proofs move to lemmas over time
(#527). The human ruled this on 2026-12-04, after #476 broke two proofs
without changing what the checker does.

Rejected: a convention without the rule and the hook, which lets new
proofs unfold the checker again.
