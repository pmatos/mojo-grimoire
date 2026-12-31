# Current decisions: lean-model

This page says what holds today for how the Lean model is built, checked and
organised.

## The package

`lean/` is one Lake package, pinned to Lean 4.36.0 in `lean/lean-toolchain`,
whose one dependency is Plausible at the tag `v4.36.0`
(ADR-2026-11-15-1905). The human ruled Plausible in on 2026-11-26 (#294),
for the generators of programs and the property tests. The model,
`MojoGrimoire`, imports it nowhere, so the spec renders no part of it. It
has seven libraries and an executable:

- `MojoGrimoire`, the model;
- `MojoGrimoireTest`, its tests. A test reads and runs a program that it
  writes as a list of lines with `MojoGrimoireTest.SourceLines`, and one
  that it writes as one text with `MojoGrimoireTest.SourceText`, not with a
  copy of those definitions;
- `MojoGrimoireCheck`, which runs the axiom check, and
  `MojoGrimoireCheckImports`, the module it imports, which Lake generates;
- `MojoGrimoireSuite`, the checks that read the programs of `tests/` from
  the disk: the printer's round trip (#499), and the elaboration recheck
  of every accepted source program (#38, ADR-2026-12-07-0953). The default
  target `suiteChecks` runs them as `mojo-grimoire check-suite`, compiled
  and on every core. It needs the input
  directory `suitePrograms`, the `.mojo` files under `tests/` and the cases
  files and templates of programs that share their setup, whose text
  Lake traces, so that a new or changed program reruns the command and
  rebuilds no module. As `#eval`s of the module, interpreted on one core,
  they took over ten minutes on 30,000 programs, and changed the check's
  hash, so the kernel replay below ran again too (2026-12-22). The command
  also runs the checks of generated programs that took Lean's interpreter from
  minutes to an hour in CI (2026-12-25): a new check that generates and runs
  many programs belongs here, not in an `#eval` of `MojoGrimoireTest`.
  It reads the cases files with a JSON reader of its own,
  `MojoGrimoireSuite.Json`: one import from Lean's own libraries links all
  of them into the executable, which then took 55 ms to start, not 10, and
  CI starts it 30,000 times in a run. A test checks that reader against
  `Lean.Json`. It reads each file of a program of several files as a
  program by itself, since it checks how the model reads and prints a file.
  Running such a program is for the sweep check and
  `MojoGrimoireTest/Driver/Files.lean` (#1817).
  The axiom check names it as a root;
- `MojoGrimoireGen`, the generators of Mojo programs on Plausible (#493):
  today the scalar fragment, `MojoGrimoireGen.Scalar`, and the shrinker,
  `MojoGrimoireGen.Shrink`, and the tables of random statements,
  `MojoGrimoireGen.Statements`. A generator is
  deterministic in its seed and its size. The axiom check names it as a
  root;
- the executable `mojo-grimoire`, whose root is the one module
  `MojoGrimoireCli` (#23). It holds only the top-level `main`, which calls
  `MojoGrimoire.Driver.main`. It is outside `MojoGrimoire` because it is an
  executable with its own `main`, which would clash with the spec's.
  The axiom check names `MojoGrimoireCli` as a root, so it is checked like
  the rest, and every build links the executable. Its first argument
  `generate`, `shrink` or `statements` runs the generator's command instead
  ([conformance-generated.md](conformance-generated.md#the-command)): one
  executable, since two top-level `main`s could not both be imported by the
  axiom check;
- `MojoGrimoireCli`, the executable's root module declared as a library too
  (#100). The axiom check imports it, and Lake builds an import first only
  when a library declares its module. Without this target, the import
  failed with "unknown module prefix 'MojoGrimoireCli'". The human approved
  this target on 2026-11-18.

## The proofs, in a package of their own

The proofs about the model live in `proofs/`, a second Lake package that
requires `lean/` by path (ADR-2026-12-13-1321): the libraries
`MojoGrimoireProofs`, the soundness proofs, the proofs about the check of
the explicit form and the lemmas they rest on, and `MojoGrimoireProofsTest`,
their tests, with `MojoGrimoireProofsCheck`, which runs `#check_axioms` over
them and the model. The human ruled on 2026-12-13 that a complete model
comes first (ADR-2026-12-13-1320), so pull requests and the merge queue
never build `proofs/`; the nightly workflow `proofs.yml` does, with
`scripts/build-proofs.sh`, and its failure blocks nothing. A model change
never edits `proofs/` to keep it building. The human ruled on 2026-12-23
that the proofs resume beside the features, the easiest first, and that no
feature waits for them. Since then `proofs/` holds only what holds against
the model, so a red night means that a change broke one more proof, and
[`proofs-broken/`](../../proofs-broken/README.md), which no build reads,
holds the rest until it is repaired. `MojoGrimoire.Soundness.Statement`
stays in `lean/`: it states soundness, and the property tests of the scalar
generator use its fragment.

Rejected: leaving the proof files in `lean/` outside the default targets,
since the axiom check requires every file of `lean/` to be imported; and a
nightly check that tolerates a recorded list of failures, since it needs a
checker of its own where the ordinary build does.

## The printer

`MojoGrimoire.Print.Source` writes a program back as Mojo source
(`Program.print`), so that generated programs can be given to the compiler
(#493, #499). The human ruled on 2026-12-03 that the model may hold it; it
implements the model, so the spec does not render it
(`MojoSpecSite.implementationModules`). Its domain is the programs that the
parser gives before inference, `parseRaw`, and on them the parser reads its
text back as the same program. `MojoGrimoireSuite` checks this round trip
on every program of `tests/` that the parser
reads, in every build. The programs of one `.cases.json` file are checked
together, as one program with all their statements. Constructs that only elaboration inserts are outside
its domain (`Program.printable`). `mojo-grimoire --print FILE` prints a file
back, to show how the model reads it.

## Property tests on generated programs

`MojoGrimoireTest.Gen.Scalar` checks, in every build, 300 programs of the
scalar fragment generated from the seeds 0 to 299 (#294): each comes back
from its printed text, is in the fragment after inference, is accepted,
is still accepted after elaboration (`checkElaborated` of what
`checkSource` returns, the tested property of #38, ADR-2026-12-07-0953), never gets
stuck and finishes, and prints what a naive reference evaluator
(`MojoGrimoireTest.Gen.Reference`) prints. The reference evaluator shares
no code with the model's execution: it wraps through Lean's `Int64` and
derives `//` from truncating division. A failure names its seed and prints
its program. Fixed seeds keep CI deterministic; the generator's own run on
other seeds is the fuzzer's job (#493).

`MojoGrimoireSuite.Generated` checks 200 programs of the whole subset
(#501) the same way, but against no reference evaluator: each comes back
from its printed text, is accepted, is still accepted after elaboration,
never gets stuck, is defined, and ends by printing its checksum. It also
checks that at least one in
twenty of them uses each construct the generator writes, so that the
generator cannot quietly lose one, and that shrinking one keeps it defined
and makes it smaller.

`MojoGrimoireSuite.Mutations` checks the rejected mutations of 40 of
those programs (#503): each reads back from its text and is rejected with
the class it is for. `MojoGrimoireSuite.Variants` checks that the
variants of 40 programs (#504) are defined with their program's outcome.
`MojoGrimoireSuite.CopyMethods` checks that a list copy of 200 programs
spelled as a method changes nothing, and `MojoGrimoireSuite.Shrinking` the
shrinker on the scalar fragment. `mojo-grimoire check-suite` runs these five.

Rejected: Plausible's `#test` with fresh random seeds in the build, which
would make CI flaky and a failure hard to reproduce.

Rejected: printing the program after inference. Inference rewrites forms
such as `x += 1` and inserts calls of methods that no program writes, so
its result is not a program of the source.

`scripts/build-lean.sh` is the one way to build all of it. It applies the
build's guards and runs `lake build --wfail`. For the executable alone, the
skill `verify` has a command with the same guards. The roadmap's layers, the core calculus,
the primitive-op layer and the abstract spec, will be namespaces of
`MojoGrimoire` as the phases add them.

Rejected: depending on Mathlib now. Nothing needs it yet, and it can come later
at the same pin with the human's ruling.

## What the Lean code may not do

What the proofs may rest on, and the rules that the human ruled on
2026-12-05 against agents that write proofs under pressure, continue in
[`lean-model-trust.md`](lean-model-trust.md), among them the pinned
statements (ADR-2026-12-05-0915).

The build fails on any warning, on a declaration that depends on an axiom other
than Lean's three standard ones, on `unsafe` or `partial` code, and on
`implemented_by`, `extern` or `init` (ADR-2026-11-15-1906). It also fails
when a `.lean` file of `lean/`, outside hidden directories, is not imported
by the check or lies outside the checked libraries; when an imported module is under neither a checked root nor a
dependency's (`Init`, `Std`, `Lean`, `Plausible`); and when a module of a
library, as `MojoGrimoireCheckImports` lists them, is under no checked root.
So a library or an executable whose sources lie outside `lean/` is not
skipped. A new dependency's root joins the list only in a reviewed change.
The check also fails when no module under one of its roots was checked, so
that a renamed library is not skipped in silence, and when any text follows
it, since it would not see a command there.

Each ban keeps the compiled code equal to the definitions that the proofs
are about. The human ruled four of them on 2026-12-04 (#544):

- native evaluation (`native_decide`, `decide +native`, and `bv_decide`
  when it reaches its SAT step), which trusts the compiled code to compute
  what the kernel would. Each adds an axiom, which the check rejects.
  Nothing in `lean/` used it; lifting the ban needs the human's ruling;
- an `init` attribute, regular or builtin, which replaces a definition's
  value when its module loads. With native evaluation it once proved
  `False`. An `initialize` block gives one;
- a definition `f._unsafe_rec` that is not `partial`: Lean compiles `f`
  from it whenever one exists, and makes its own only as a `partial`
  definition, which the check accepts. The check looks at the shape, so
  code that runs during the build could still add a `partial` one; review
  guards that, as it guards all such code;
- direct use of `runST`, `runEST`, the token type `Void` or
  `Void.nonemptyType`, `Void.mk`, anything of `ST.Out` and `EST.Out`, and the
  primitives of `ST.Prim`. For code that uses one state token twice, the
  kernel takes two reads of a reference to give the same value, while the
  program reads twice and can see a change. Code that passes a token by hand
  names the token's type or the result that carries it, in its own binders or
  in a proof from which `Classical.choose` draws it, so theorems follow this
  rule too. Direct use of a private declaration of Lean or of a dependency
  that itself uses one of these is rejected too, since one of them hands its
  caller's code to `runST`. A safe public wrapper that did the same would need
  a new rule; none exists in Lean 4.36. A proof that unfolds `ST` is rejected;
  none exists in `lean/`.

Rejected: allowing native evaluation when the check reruns the term and gets
`true`. The rerun runs the same compiled code, so it confirms any mismatch.

A macro, an elaborator or a keyword syntax for `#check_axioms` other than
the check's own fails it, since Lean would try it first; and
`scripts/build-lean.sh` fails unless Lake's log of the check's own module
holds its success line, which catches any takeover that stops the check from
running. The human ruled both on 2026-12-04 (#537).

Lake refuses to write `MojoGrimoireCheckImports` when an executable's root
is not a library's module, or is built from another file than that module's,
since the check would not see the code that the executable runs. After
building the check, the script runs `lake build --no-build`, which fails if
building the check rebuilt anything that the first build had built.

Lean code can add a declaration that the kernel never checked, for example
with `addDecl` under `set_option debug.skipKernelTC true`. The axiom check
reads the declaration's axioms, not its proof, so it accepted a theorem of
`False` made so. After the check passes, `scripts/build-lean.sh` runs
`lake env leanchecker --fresh MojoGrimoireCheck`, which replays every
declaration that the check's module imports, Lean's own included, into a
fresh kernel, and fails on that theorem (the human, 2026-12-04, #545). Lean
skips `unsafe` and `partial` declarations, which no checked declaration may
use. The replay takes about two minutes on a fast machine, more in CI, on one
core. The script records a passing replay with the hash of the check's module
and its imports, and skips it while that hash stays the same, so the
conformance hook's second call of the script costs nothing. Code that runs
during the build could write that record; review guards it, as it guards
all such code. Without `--fresh`,
leanchecker replays each module on a thread of its own, and it crashed on two
of the libraries.

Rejected: replaying only this package's declarations with
`Environment.replay` in the check itself. It is cheaper, but the human chose
Lean's own tool.

The lakefile is trusted configuration, which review guards: the check
defends against Lean source, not against a change to `lean/lakefile.lean`, a
high-stakes path (the human, 2026-12-04, #537). A reviewer of a lakefile
change looks for these routes past the check (#548):

- **A new `require`.** The modules of a required package are not checked, and
  its root would have to join `dependencyRoots` in `Axioms.lean`.
- **A moved build directory.** `buildDir`, `leanLibDir`, or another name for
  the `MojoGrimoireCheck` library or its root moves the check's trace.
  `scripts/build-lean.sh` reads the trace at the default path, so it would
  still read a passing one left there by an earlier local build. CI's cache
  key hashes `lean/lake*`, so CI builds cold after such a change.
- **`enableArtifactCache`.** The package's own setting beats
  `LAKE_ARTIFACT_CACHE=false`. Restored outputs carry the trace of the build
  that made them, so this matters only with a poisoned cache.
- **Native code in the executable.** `moreLinkObjs`, `moreLinkArgs` (such as
  `-Wl,--wrap=`), `extern_lib`, `precompileModules`, `dynlibs` and `plugins`
  can put code that the check never sees into the binary that the conformance
  suite runs.
- **Compiler options.** `moreLeanArgs`, `weakLeanArgs` and `leanOptions` can
  change how modules compile, for example `debug.skipKernelTC`. `leanchecker`
  catches a declaration that the kernel never checked (#545).
- **Custom targets.** `target`, `needs` and `extraDepTargets` run Lean code
  from the lakefile during the build, which could write the check's trace.
- **A dependency's target named `MojoGrimoireCheck`.** `lake build
  MojoGrimoireCheck` could pick it, depending on package order (not verified).

Rejected: judging a module by where its `.olean` lies. A lakefile setting
can move this package's `.olean` files among a dependency's.

No file in git lists the modules of `MojoGrimoire`, `MojoGrimoireTest` or
`MojoGrimoireGen`: each builds every module under its directory, by Lake's
globs. `MojoGrimoireSuite` and `MojoGrimoireCli` build from their root module
alone; a module added under their directories must be imported from that root,
or the check reports it. The target `checkImports`
writes `.lake/gen/MojoGrimoireCheckImports.lean`, one import for each module
of the libraries, and the axiom check imports it and names it as a root
too, so Lean checks every
module in an ordinary import, with its attributes and extensions loaded. A
PR that adds a module touches no Lean list; its spec section goes in the
chapter of its area. The human ruled this on 2026-12-04 (#525). Rejected:
an import list kept in git and checked by a hook, on which two PRs that add
neighbouring modules still conflict. Also rejected (#530): loading the
compiled modules inside the check, which left `@[csimp]` and other
extensions empty.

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
constructor's index.

Rejected: staying on Lean 4.35.0 to avoid the exception, which stops every
Lean update; and `genCtorIdx false`, which breaks `noConfusion`.

Rejected: `#print axioms` lines per theorem, where a missing line passes in
silence.

## How proofs use the checker

A proof reaches a function of the checker only through lemmas that state
what it does, one case at a time, next to the function
(ADR-2026-12-04-1042). Only those lemmas unfold the function, and no source
names a matcher that Lean generates, such as `checkSimple.match_5`. The rule
binds new proofs and proofs that a PR rewrites. A proof through which a PR
only passes an argument or a premise may wait (the human, 2026-12-07), and
older proofs move to lemmas over time, starting with `checkSimple`,
`checkExpr` and `placeTy`.
The struct-parameter proofs use `Check/EnvCases.lean`, `Check/PlaceCases.lean`,
`Check/ArgCases.lean` and `Check/CallCases.lean` (#34). The destruction
proofs use the program-table lookups in `Check/EnvCases.lean` (#35).
Element-read proofs also use `Check/ElementRead.lean` (#36).
Lemmas for `checkSimple` are in `lean/MojoGrimoire/Check/StmtEquations.lean`
and, in the proofs, in `Check/StmtCases.lean`, `Check/PrintCases.lean`,
`Check/ListElementWrite.lean`, `Check/ListMethods.lean` and
`Check/RefFacts.lean`. Those for `checkDecl` and `checkDeclInput` are in
`Check/DeclCases.lean` (#527).
The hook `no-generated-matchers` rejects `.match_` followed by digits in
`lean/` and `proofs/`, except in `MojoGrimoireTest/AxiomsBans.lean`, which
tests the axiom check on a matcher of Lean's own. The human ruled this on
2026-12-04, after #476 broke two proofs without changing what the checker
does, for `lean/`, where the proofs then were. On 2026-12-28 the human
extended the hook to `proofs/`.

Rejected: a convention without the rule and the hook, which lets new
proofs unfold the checker again.
