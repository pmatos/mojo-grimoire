import VersoManual
import MojoGrimoire.Check.Logic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Logic`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The test of a struct operand: readable blocks" =>

:::moduleDocs
:::

The test of a struct operand of `and` and `or`. Mojo tests
such an operand with its struct's `__bool__`, and converts what that
returns with `__mlir_bool__`, which only a `Bool` implements. Inference
makes the test a call of `S.__bool__` when the operands have different
types (`MojoGrimoire.Parse.toBool`), which validation checks as any
call. When both have the struct type `S`, the operator gives the operand
that decides, and the test of the left one is no call of its own: it is
checked here as that call would be, its operand passed to `self` as an
argument (`MojoGrimoire.Check.checkArg`), without being checked again
(`passLeft`). The left operand's test comes before the right operand is
checked, as Mojo converts the left operand first (`leftTest`).

:::readable MojoGrimoire.Check.passLeft MojoGrimoire.Check.testOperand (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit)
*Rule: the test of a struct operand.* A struct operand of `and` or `or`
is tested with its struct's `__bool__`, which takes only `self`, as the
declaration's check requires. What it returns must be a
$`\mathsf{Bool}`: anything else lacks `__mlir_bool__`, which converts
the result, and is `missingMethod`. This holds for the calls of
`__bool__` that inference makes, and for the left operand when both have
the same struct type, which the operator gives without a call of its
own. That operand is passed to `self` as an argument of a call is, from
the state before it was checked, or, for a place, from the state after
it. The receiver's misfit comes before the result's, as Mojo reports
them. Before all of it, a `__bool__` that takes another number of
operands than one is `arityMismatch` (`operatorMisfit`), as Mojo resolves its signature there.

A `mut self` takes only a place that may change (`immutablePlace`) or
a mutable returned reference, and no temporary, which Mojo
reports as a value that may not change (`immutablePlace`). An
`out` or `deinit` `self` takes nothing (`invalidConvention`), where Mojo takes a `deinit self` as it takes a `var self`.

The left operand is not checked a second time, whatever its form: a
place, a call, an operator or a nested test (`passLeft`). That
check would start from the same state as the first and check the
operand by reference, as the first did, which fits wherever its value
did. Only the passing to `self` remains, from the state before the
operand, or, for a place, from the state after it. Checking it again
would double the cost at each level of a nested left operand.

A `var self` gets a copy of the left
operand on either path, even of a temporary or a transfer, since the
left operand may be the result: a struct that is not `ImplicitlyCopyable`
is `implicitCopy`. On a same-type test a `deinit self` takes that copy
too, which Mojo reports before anything else of the test, though the
model then rejects the convention; on a mixed one the model rejects the
convention first. The model moves a transfer $`p\,\hat{}` out of
$`p` there, where Mojo, on the left of a mixed `and` or `or`,
only borrows it and leaves $`p` initialized.
:::

:::readable MojoGrimoire.Check.sameTest MojoGrimoire.Check.leftLacks MojoGrimoire.Check.leftTest MojoGrimoire.Check.copiedLate MojoGrimoire.Check.copiedValue MojoGrimoire.Check.leftConvention MojoGrimoire.Check.checkedBinaryTy
*Rule: the left operand of `and` and `or` comes first.* Mojo
converts the left operand of `and` or `or` with `__bool__` before it
looks at the right one. Once the left operand's own expression is
typed, a type that lacks `__bool__`, found from its form (`leftLacks`,
`lackingTy`), is `missingMethod`, whatever the right operand holds, an
unknown name included; an integer literal is left to checking, and so
is a call of `__bool__` that inference made, whose test `testOperand`
checks: its `var self` copy comes before a result that is no
$`\mathsf{Bool}`, a struct included. Once the
left operand is checked, its test (`leftTest`) comes before the right
operand is checked: the call of `__bool__` that inference made, its
receiver's misfit or copy and a result that is no $`\mathsf{Bool}`, or,
when both operands have the same struct type (`sameTest`), the test that
`testOperand` checks, then a type that lacks `__bool__`. Both operands
have the same struct type when the left one's checked type is a struct
that declares `__bool__` and inference converted neither operand, as it
converts such a struct operand beside an operand of another type; this
reads no operand's form, so a chain of tests costs one check of each.

The left operand is checked by reference, uncopied, and copied where
checking it as a value copies what it gives (`copiedValue`): a place, or
a call or a method call that returns a reference. That copy comes before its test, but
when both operands have the same struct type and their struct's
`__bool__` borrows `self` (`copiedLate`), or are both lists, whose
`__bool__` does (`checkBinary`): then it comes once the right
operand is checked, so the right operand's own errors come first, as the
pin reports them. A `var` or `deinit` `self` takes a copy as the left
operand is tested, which comes first. On a same-type test, an `out` or
`deinit` `self`, which the model rejects (`invalidConvention`) where the
pin takes a `deinit self` as a `var self`, is rejected only once
the right operand is checked (`leftConvention`), so that the right
operand's errors come first; the test's other checks keep their place.

Once both operands are checked (`checkedBinaryTy`), the places among them
that are read late are checked again, but for `and` and `or`, whose
operands are read when tested; the operation then has the type that its
operands' types give, and only then is what a literal operand reads late
checked again (`recheckLiterals`), since Mojo reports a
misfit of the types first. The test of a struct operand on the right of
`and` or `or` is checked there, and then a test of an $`\mathsf{Int}`
or a list is `typeMismatch` in a program that holds a constant test
that makes code dead (`rejectFolded`).
:::

:::readable MojoGrimoire.Check.typedSimdLeft
*Rule: a comparison that only the type phase converts.* A literal on the
left of a comparison that holds an inner literal of another length than
one where an $`\mathsf{Int}` is expected is checked without conversion,
which finds errors Mojo does not report. Mojo fails
SIMD's constraint of that inner literal only when it instantiates the
call. So when the other operand is no literal, the comparison is not
checked without conversion for another reason (`keepsBefore`), and the
left literal
fits the other operand's type, with that inner literal fitting as Mojo types it, as off the left (`literalFits`), the type phase types
the left literal and checks the right operand, read by reference.
:::

```pins
MojoGrimoire.Check.passLeft 13571746956108372317

MojoGrimoire.Check.testOperand 12060670927987126829

MojoGrimoire.Check.operatorArity 178871593714400395

MojoGrimoire.Check.operatorMisfit 9215680027990845174

MojoGrimoire.Check.sameTest 4115580479134802105

MojoGrimoire.Check.leftLacks 9022551581657462585

MojoGrimoire.Check.leftTest 16978859277636232315

MojoGrimoire.Check.copiedLate 3022515076057448647

MojoGrimoire.Check.copiedValue 16782861134307614584

MojoGrimoire.Check.leftConvention 12944122291092395446

MojoGrimoire.Check.checkedBinaryTy 6844131796432595774

MojoGrimoire.Check.typedSimdLeft 17334420827578291007
```
