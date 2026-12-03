# Current decisions about soundness

The agreed Phase 2 theorem concerns the actual checker and interpreter.
For every accepted program in the stated fragment and every amount of
fuel, running its elaboration at the default depth must finish or report
fuel exhaustion or an out-of-bounds index. An ownership or type error
gives `stuck` and is forbidden. The statement also applies to the checked
driver by unfolding its successful-check branch (ADR-2026-12-03-1316).

The [elaborator and interpreter](semantics-interpreter.md#the-interpreter)
model ownership at run time. Reading or printing a moved or uninitialized
value, destroying it twice, or reading through a reference to a destroyed
value stops the interpreter with `stuck` (#31).

The human agreed the sequence in epic #30 on November 16, 2026. The first
fragment (#32) has a single scalar `main`. Later issues widen the syntax
through calls, structs, destruction, lists and references. The full
soundness theorem and preservation of acceptance by elaboration together
form gate G2. On December 3 the human chose a single source domain for
both theorems (#459). Soundness covers every accepted source program
after one elaboration. Preservation directly rechecks the generated
drops in that elaboration. The source domain excludes inserted drops,
temporary operations and hidden temporary names. A malformed declaration
or member order uses the complete default order (#458). A theorem about
a separate evaluator was rejected because it would require a proof
connecting that evaluator to the executable.

The shared input is `Core.SourceProgram`. Its grammar includes inferred
and desugared expressions, earlier initializers retained for checking, and
core programs built by hand. It excludes explicit ownership operations
and names reserved for their hidden cells at every depth. Its membership
depends only on syntax. A struct declaration name uses the same non-keyword
identifier rule as the text parser. Hidden type uses marked with `$` remain
in the grammar, but a hand-built declaration cannot introduce a struct under
that marker. `Elab.elaborateSource` produces an
`ElaboratedProgram`. Erasing that result recovers the exact original
source (`stripProgram_elaborateSource`, #38). The Lean proposition
`SourceSoundness` states the whole-language obligation on this domain.
`SoundOnSource` applies the same obligation to any source fragment (#32).

Theorem `soundScalarMain` proves `SoundOnSource ScalarMain` (#32).
It applies to every accepted source program consisting only of a parameterless main over
`Int` and `Bool`, including nested declarations, assignments, arithmetic and
comparisons, short-circuit logic, print, branches and while loops. The
stronger `runScalarMain` allows every interpreter stack depth as well as
every amount of fuel. In a frame that agrees with the checker, the
evaluator reads a live initialized scalar variable at its checked type or
exhausts its fuel or depth budget. A branch join can mark a variable as
possibly uninitialized even when the branch actually taken assigned it.
Such a scalar holds either its typed value or a blank. A field of a
partly built struct retains storage of its declared type. An alias holds
no storage of its own, so its empty held-parts list says nothing about
whether its target is initialized. Each owned local has a separate root
cell in the store, so a scalar assignment updates its own cell.
In a source frame containing owned scalar locals, a successful flow check
of a scalar expression gives a typing derivation at its returned type
and preserves the entire frame. This covers both reference modes and the
integer-literal overload's right operand. Conditions require a Boolean,
print arguments have a scalar type, and an initializer has its declared
target type.
The checker visits both arms of a branch. Its loop head can require a
second body check, whose assignment effects reestablish the same frame
for every later iteration. Execution starts from the actual successful
flow check of main and includes destruction of its final owned locals.
Elaboration preserves the entire scalar source syntax. Every declaration
uses an ordinary name and scalar type, so it requires no hidden
ownership slot (`elabProgram_scalar_source`).
