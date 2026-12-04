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
source (`stripProgram_elaborateSource`, #38). The checked interpreter and
the typed source entry `Check.checkSource` reuse this single elaboration
for instantiation and execution. `Check.checkElaborated` rechecks its
actual explicit input with the type, flow and instantiation tiers. Its
agreement with source checking is proved for any program whose terms
are identical after elaboration (`checkElaborated_of_fixed`). The
general induction over inserted ownership operations remains in #38.

The Lean proposition `SourceSoundness` states the whole-language
obligation on this domain. `SoundOnSource` applies the same obligation to
any source fragment (#32).

The explicit checker validates ordinary expression cleanups as well as
hidden cells. A short-circuit expression joins the lifetime of a slot
whose destruction depends on taking the right operand. A getter that
Mojo loads late retains its receiver and releases its slots at load, in
the order the consuming operation reads its operands. Borrowed arguments
must remain available after pre-call destruction.

Ordinary calls copy `var` arguments before they load deferred getters. A
borrowed one-element integer literal retains its operand until that load,
including the fill of any temporary cell named for it.

Elaboration preserves declaration and member order, including the fallback
for malformed metadata. The executable checker obtains the same signatures,
type and copy policies, recursive field graph, and complete struct
resolution verdict on either side (`DeclPreservation`, #38).

The whole-program diagnostic deciding whether to check folded conditions is
preserved for every program (`programFolds_elabProgram`), including full-precision
integers that differ from their fixed-width runtime values. The test that
schedules the stricter index check is also preserved (`indexedCalls_elabProgram`).

Every storage check uses the same declaration information after elaboration.
For all initial checker states, explicit destruction, scope exit and function
exit return the same result and record the same instantiation events. When a
place itself is elaborated, its field path, type and index shape agree, and
reading, copying or transferring its storage preserves every successful result
and final state. Its index operands are checked as expressions (#38).

The global type pass carries the exact ordered missing-return list if valid
bodies keep their missing returns. The global flow and folded passes each
carry acceptance from valid bodies. These statements quantify only over
actual source declarations, including destructors with fieldwise receiver
lifetimes. Combined with the two independently proved mode-selection
equalities and instantiation invariance, they reduce direct acceptance of
the entire explicit program to preserving its selected body validations
(`ValidationPreservation.checkElaborated_of_bodies`, #38). Preservation
of arbitrary individual bodies remains to be proved.

For accepted source, every temporary-origin declaration generated immediately
before a statement succeeds in the explicit program’s declaration environment
(`TempPrefixPreservation.checkedSource_prefix`). The starting counter and
all higher numbers must be fresh in the current scope. This holds at entry
with ordinary source parameters. The exact resulting state contains the new
blank cells, the remaining counter is still fresh, and checking the full
sequence reduces to checking the single rewritten statement there. The result
covers temporary naming for every constructor, including conditionals and
loops. Acceptance of that rewritten statement and any later last-use drops
remain part of the general body proof (#38).

A reachable flow check of an ordinary owned variable’s explicit copy
establishes that its whole value is readable, even after field writes
have changed its held or touched paths. With a distinct owned-slot
order, the emitted copy checks at the same type. Its exact resulting
state ends the last-use slots selected for that copy
(`RootCleanup.accepted_copy_rechecks`, #38). More generally, explicitly
ending distinct readable owned roots in order changes just their visible
bindings. A statement discarding a copy performs the final release
exactly once inside its expression. Its complete single-statement block
checks directly (`RootCleanup.checked_discard_copy`). For any sequence
of such copies, including repeated uses of different variables,
`CopySequence.checked` proves that the actual transformed block also
passes the reachable flow phase and preserves every live-after binding. A generated temporary can also be filled and immediately ended
when its checked operand gives the issued type and preserves that cell.
For a free call or a method on directly named whole variables, pre-call
destruction protects each borrowed argument, including a variable that
also appears by value. With a distinct owned-slot order, readable
dying owned inputs and readable non-alias bindings for the retained
arguments, the actual lowered call checks at the original result type
and consumes precisely its scheduled roots. Method selection uses the
same receiver type before and after the releases
(`CallLive.checked_call`, `CallLive.checked_method`, #38). These
results cover calls without an in-place replacement target.

On a reachable flow path the accepted source call itself establishes
whole initialization for every directly named non-alias input. Its
ordinary pass checks, deferred reads and reference-result requirements
prove this across all accepted parameter conventions. A `mut` or `ref`
argument can change which older references are valid. The call
preserves the variable records, phase and reachability across that
change. Consequently, when the caller's distinct whole slots agree
with the actual bindings and a method's receiver type agrees with its
declared type, the original successful call proves that the actual
lowered call succeeds and consumes its selected roots
(`CallInput.accepted_call`, `CallInput.accepted_method`, #38).
These results use the same declaration environment on both sides.
They leave general subexpressions, operations through local aliases,
in-place replacement, and bodies with branching and loops to #38.

The complete result `ManagedProgramPreservation.checkedSource_rechecks`
applies to programs whose ordinary free functions and methods return by value
(including `None`) and contain only `pass` statements, with no explicit struct
initializer or destructor. Fields, parameter types, declaration order and
the numbers of declarations and arguments are unrestricted. If the typed
source entry accepts, the actual explicit program it returns passes all
three checking tiers. It may have arbitrarily many generated strict drops.
Arbitrary function, initializer and destructor bodies remain in #38.

After a return, or after both arms return, the suffix retains name and type
checking. No ownership state reaches it, so reading a formerly live or
blank slot there causes no uninitialized-use error. With a continuing
branch, flow checks apply to its state as usual (#38).

Theorem `soundScalarMain` proves `SoundOnSource ScalarMain` (#32).
It applies to every accepted source program consisting only of a parameterless main over
`Int` and `Bool`, including nested declarations, assignments, arithmetic and
comparisons, short-circuit logic, print, branches and while loops. The
stronger `runScalarMain` allows every interpreter stack depth as well as
every amount of fuel. In a frame that agrees with the checker, the

The checker proofs for whole slots cover both body passes. After any
accepted initialized declaration, immediately destroying the root succeeds
and records exactly one move. Filling a declared hidden cell and destroying
it also succeeds. Conditional destruction handles an already empty slot;
a strict destruction of the same slot fails on a reachable flow path. For a
parameterless function whose only declaration initializes a managed local
from a nullary call, the actual function elaborator inserts a strict drop
and the body checker accepts its result in the same declaration environment.

After temporary naming and lifetime elaboration, no cleanup target equals
a source place in the expression’s live list. The elaborator represents
container and alias dependencies through canonical storage slots. The
complete target traversal includes nested indices, deferred operand loads
and both sides of short-circuit expressions. The theorem covers every
source expression (`sourceExpr_keeps_live_slot`, #38).

A strict or conditional destruction at an arbitrary owned field path has
an exact checker-state transition when its pieces can end. Successful
expression cleanup leaves every other root’s visible variable record
unchanged, including when a mutable reference supplies the destruction
target. In ordinary functions each owned slot is a whole root. For a live
source variable, both cleanup from an elaborated expression and the
function’s entry destructions preserve that record (`sourceCleanup_keeps_root`,
`entryDrops_keeps`, #38).

The complete destruction preamble of an ordinary function also passes
the type and flow checkers in their real initial parameter state for any
body with distinct parameter names. In particular, `checkBlock` accepts the entire
elaborated empty body for every accepted signature, including
all inserted destructions of unused owned arguments
(`entry_accepts`, `elabFun_empty_accepts`, #38).

The complete native `checkFun` and `checkMethod` actions preserve every
accepted empty free function or method that reports no missing return,
including its events. No bounds or separate restrictions on the parameters,
origin or declared types are needed for that implication. The actual lowered
program can contain arbitrarily many strict parameter drops. The comparison
also covers diagnostic results on value-returning functions with ordinary
parameters, including missing returns, using `checkBody_empty_elabProgram`.
The actual source spelling with one or more `pass` statements also preserves
the entire body verdict for ordinary parameters and a value result
(`PassBodyPreservation.pass_body_eq`). Initializers and fieldwise
destructors have different receiver obligations.

The first part of #32 defines the scalar grammar and proves the empty
main case of the statement. In a frame that agrees with the checker, the
evaluator reads a live initialized scalar variable at its checked type or
exhausts its fuel or depth budget. A branch join can mark a variable as
possibly uninitialized even when the branch actually taken assigned it.
Such a scalar holds either its typed value or a blank. A field of a
partly built struct retains storage of its declared type. An alias holds
no storage of its own, so its empty held-parts list says nothing about
whether its target is initialized. Each owned local has a separate root
cell in the store, so a scalar assignment updates its own cell.
In a source frame containing only owned scalar locals, a successful flow check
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
