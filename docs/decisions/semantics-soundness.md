# Current decisions about soundness

The six main theorems hold for today's model since 2026-12-25, for the
programs that [their conditions](semantics-soundness/covered-programs.md)
admit. Other proofs below are still under repair. The human ruled on
2026-12-13 that a complete model comes first (ADR-2026-12-13-1320), and on
2026-12-23 that the proofs resume beside it. The proofs that hold build
nightly in `proofs/`, outside the PR gate (ADR-2026-12-13-1321); the others
are in [`proofs-broken/`](../../proofs-broken/README.md). Their module names
start with `MojoGrimoireProofs` instead of `MojoGrimoire`; their
declarations keep their names. Apart from the main theorems, this page
records what was proved when the proofs last held together, at bff26822.

The agreed Phase 2 theorem concerns the actual checker and interpreter.
For every accepted program in the stated fragment and every amount of
fuel, running its elaboration at the default depth must finish, end
itself with an exit code, propagate an unhandled error, or report fuel
exhaustion, an out-of-bounds index, a negative exponent or an operation
`outside` the subset, such as the least `Int` `// -1`, for which the model
gives no result. An ownership or type error gives `stuck` and is
forbidden, and so is the use of an address where no value is. The
statement also applies to the checked driver by unfolding its
successful-check branch (ADR-2026-12-03-1316).

The human ruled on 2026-12-23 that `outside` is permitted: the theorem
says that no accepted program gets stuck, and nothing of a run after it
leaves the subset. Rejected: leaving those operations out of the
fragments, since they would then lose every program that divides two
`Int`s.

A read of memory that a program has allocated and not yet written ends
`outside` today, not in the error for an address where no value is, so
`Allowed` alone would permit it. No program of the fragments has such
memory. A fragment that admits it first needs the model to give the error
there.

The [elaborator and interpreter](semantics-interpreter.md#the-interpreter)
model ownership at run time. Reading or printing a moved or uninitialized
value, destroying it twice, or reading through a reference to a destroyed
value stops the interpreter with `stuck` (#31).

The human agreed the sequence in epic #30 on November 16, 2026. The first
fragment (#32) has a single scalar `main`. The second (#33) has any
number of scalar functions, with `read`, `var` and `mut` parameters,
calls, `return`, argument exclusivity, the order of evaluation and the
frame of a call. Later issues widen the syntax through structs (#34),
destruction (#35), lists (#36) and references (#37). The full
soundness theorem, with a clean axiom audit, is gate G2. On December 3
the human chose a single source domain for soundness and for
preservation of acceptance by elaboration (#459). Soundness covers every
accepted source program after one elaboration. Preservation, a tested
property, asks that the checker directly accept the generated drops in
that elaboration. The source domain excludes inserted drops,
temporary operations and hidden temporary names. A malformed declaration
or member order uses the complete default order (#458). A theorem about
a separate evaluator was rejected because it would require a proof
connecting that evaluator to the executable.

The shared input is `Core.SourceProgram`. Its grammar includes inferred
and desugared expressions, earlier initializers retained for checking, and
core programs built by hand. It excludes explicit ownership operations
and names reserved for their hidden cells at every depth. Its membership
depends only on syntax. A struct declaration name is a non-keyword
identifier, by `Core.Name.keywords`; the text parser also rejects the
words that Mojo reserves beyond those, and `None`, so every struct it reads
has such a name. Hidden type uses marked with `$` remain
in the grammar, but a hand-built declaration cannot introduce a struct under
that marker. `Elab.elaborateSource` produces an
`ElaboratedProgram`. Erasing that result recovers the exact original
source (`stripProgram_elaborateSource`, #38). The checked interpreter and
the typed source entry `Check.checkSource` reuse this single elaboration
for instantiation and execution. `Check.checkElaborated` rechecks its
actual explicit input with the type, flow and instantiation tiers. Its
agreement with source checking is proved for any program whose terms
are identical after elaboration (`checkElaborated_of_fixed`).

The human ruled on 2026-12-07 that preservation in general is tested, not
proved (ADR-2026-12-07-0953). Every build checks that `checkElaborated`
accepts the elaboration of each source program that `checkSource` accepts:
every such program under `tests/` (`MojoGrimoireSuite`) and every
generated program of `MojoGrimoireSuite.Generated` and
`MojoGrimoireTest.Gen.Scalar`. The results proved under #38 and listed
below stay. Where one of them names a step that remains, that step is not
planned. Soundness for structs (#34) and destruction (#35) proves what
it needs about inserted drops inside its own invariant, not through
`checkElaborated`. Rejected, by the human's ruling: finishing the general
proof against the executable checker. No soundness theorem uses it, and it
is tied to the executable checker's order of errors, so every change to
that order is proof work.

The Lean proposition `SourceSoundness` states the whole-language
obligation on this domain. `SoundOnSource` applies the same obligation to
any source fragment (#32).

## Results

Each result of epic #30 has a file of its own under
[`semantics-soundness/`](semantics-soundness/), listed here in reading order
(ADR-2026-12-04-1122). A PR that proves a new result adds its file and one line
here.

- [What the main theorems cover](semantics-soundness/covered-programs.md)
- [The scalar fragment](semantics-soundness/scalar-main.md)
- [Programs of scalar functions](semantics-soundness/scalar-functions.md)
- [Structs, copies and moves](semantics-soundness/structs.md)
- [Explicit initializer calls and bodies](semantics-soundness/initializers.md)
- [Mutable struct parameters and field writes](semantics-soundness/struct-writes.md)
- [List locals](semantics-soundness/list-locals.md)
- [Reading and changing list elements](semantics-soundness/list-elements.md)
- [Borrowing a list and its elements](semantics-soundness/list-passing.md)
- [Destruction](semantics-soundness/destruction.md)
- [References](semantics-soundness/references.md)
- [References in the shared grammar](semantics-soundness/reference-grammar.md)
- [Declaration and member order](semantics-soundness/declaration-order.md)
- [Folded conditions and indexed calls](semantics-soundness/folded-conditions.md)
- [Storage checks](semantics-soundness/storage-checks.md)
- [From valid bodies to a valid program](semantics-soundness/body-validation.md)
- [Cleanups in expressions](semantics-soundness/expression-cleanups.md)
- [Scalar expression statements](semantics-soundness/expression-statements.md)
- [Whole slots](semantics-soundness/whole-slots.md)
- [Cleanups keep live slots](semantics-soundness/live-slots.md)
- [Destruction at a field path](semantics-soundness/field-destruction.md)
- [Destruction at function entry](semantics-soundness/entry-destruction.md)
- [Empty and pass-only bodies](semantics-soundness/empty-bodies.md)
- [Generated temporary declarations](semantics-soundness/temp-prefix.md)
- [Last-use copies](semantics-soundness/copies.md)
- [Filling and ending a temporary](semantics-soundness/temp-end.md)
- [Borrowed arguments at a call](semantics-soundness/call-borrows.md)
- [Accepted calls](semantics-soundness/call-input.md)
- [Programs with managed parameters](semantics-soundness/managed-program.md)
- [Code after a return](semantics-soundness/returns.md)
- [Destruction in the type pass](semantics-soundness/type-pass.md)
- [Expressions under the elaborated program](semantics-soundness/program-swap.md)
- [References to calls with releases](semantics-soundness/ref-targets.md)
- [Hidden cells and the positions of releases](semantics-soundness/hidden-cells.md)
- [Initializers and destructors](semantics-soundness/receivers.md)
- [Body cores: folded conditions](semantics-soundness/body-cores.md)
- [The second pass on leaves and places](semantics-soundness/second-pass.md)
