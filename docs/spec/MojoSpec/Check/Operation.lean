import VersoManual
import MojoGrimoire.Check.Operation
import MojoGrimoire.Check.Fit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Operation`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Operations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.operation
*Definition: an operation.* An operation, such as a call, a method call,
`print`, `String`, `len`, `range` or an operator, evaluates its operands,
and then takes them in its steps. The changes that the late getters among
its operands make wait for it (`settleSteps`): each is made once the
operation is done, after those of the operations nested in its operands
and before what an enclosing operation locates after it. No change waits
past the end of a statement, of a branch or of a loop's body. A late
getter that raises where nothing may is an error no later than at the end
of the outermost operation. The operand of `-`, `~` and `not`, the two sides of
`and` and `or`, and the index of a list are not such operands: a getter there is called at once.
:::

:::readable MojoGrimoire.Check.turnLiteral
*Rule: a literal built in its turn.* A literal passed `ref` as the index
of a late getter is built as it is located, in the steps of a literal
(`settleSteps`): the changes of the late getters among its elements are
made then, before the operands after it are located, and it reads no
place later.
:::

:::readable MojoGrimoire.Check.rejectAfter MojoGrimoire.Check.rejectMisfit
*Rule: an error found from types.* An error found from the types of
operands, before they are read, is reported once the operands are typed
in the type phase (`inTypePhase`): an error inside an operand, which Mojo finds as it types it, comes first, and an error of a later
phase, such as a read of an uninitialized value, comes after it.
:::

:::readable MojoGrimoire.Check.callOrder (pin := MojoGrimoire.Check.arityMisfit)
*Rule: the order inside a call.* Mojo reports a call's errors in
this order: each argument's own expression, in full,
left to right, the errors of a call nested in it included; the number of
arguments; each argument's type and mutability, left to right, the
receiver of a method first; the implicit copies; and the exclusivity of
the arguments passed by reference, whose locations are found before the
arguments are checked. Validation checks the arguments in one pass and puts its errors in that
order where they meet. A wrong number of arguments comes once the
arguments' own expressions are typed, before any argument is checked
(`arityMisfit`, `rejectMisfit`). Each argument's own expression is
checked once, and an error inside it comes at once; a failed match waits
for what comes after its argument (`deferMatch`). A call is an operation
(`operation`).
:::

:::readable MojoGrimoire.Check.rejectSliceReceiver
*Rule: a slice of a value that takes none.* A value whose type has no
getter for a slice is rejected once the parts of the slice are typed. An
array has other getters, so the error is `noMatchingMethod` of
`__getitem__`, a tuple, a number and a vector take an integer, and a dictionary a key, so the error is
`typeMismatch`. Any other value takes no slice, and the error is
`notAList`.
:::

```pins
MojoGrimoire.Check.operation 14275394822768336588

MojoGrimoire.Check.rejectAfter 6631156798241556546

MojoGrimoire.Check.rejectMisfit 10153403368702689558

MojoGrimoire.Check.callOrder 8785426352198096248

MojoGrimoire.Check.arityMisfit 183623437602831817

MojoGrimoire.Check.turnLiteral 16557516624300001907

MojoGrimoire.Check.rejectSliceReceiver 13260663738518641279
```
