import VersoManual
import MojoGrimoire.Check.Pass
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Pass`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Checking helpers: readable blocks" =>

:::moduleDocs
:::

Helpers for the checking of expressions (`MojoGrimoire.Check.Expr`):
lifting the program's tables into validation, comparing types, the
result of a call that returns a reference, and passing a place to a parameter, which reads it by its convention: `read`
and `ref` pass the location, which must be initialized, `mut` also needs a
place the function may change, and `var` copies it implicitly
(`MojoGrimoire.Check.Transfer`). A misfit is reported as the call's fit
says (`MojoGrimoire.Check.Fit`). Each error has its phase
(`CheckError.phase`). An error of the instantiation phase, in an argument
of `range`, may be recorded instead of thrown (`lateErrors`), so that the
errors report in Mojo's order of passes. What a call types before it reads its first argument is in
`typeFirst`. A module outside the mutual block of validation of
expressions is given the checks of the expressions inside the ones it
checks as `Below` says.

:::readable MojoGrimoire.Check.Below
*Definition: a check below a bound.* A check of the values of a type no
larger than a list of expressions $`r`, each given with a proof of that
bound. The modules outside the mutual block of validation of expressions
are given so the checks of the expressions and places inside the
expressions they check, so that validation's recursion still ends.
:::

:::readable MojoGrimoire.Check.lift MojoGrimoire.Check.expect
*Definition: helpers.* `lift` runs a lookup of the program's tables inside
validation, and `expect` rejects a type other than the one expected,
unless it is a function type that converts to it (`fnConverts`).
:::

:::readable MojoGrimoire.Check.checkTemp
*Rule: a temporary origin cell.* Filling a hidden cell requires owned
storage of the value's type and, in the flow check, an empty cell. The
fill initializes the whole value.
:::

:::readable MojoGrimoire.Check.lateErrors
*Definition: recording a later error.* In an argument of `range`, an error
of the instantiation phase, a constant index out of range
(`CheckError.phase`), or a nested literal's failed SIMD constraint,
`noMatchingInit` of $`\mathsf{Int}`, is recorded instead of thrown, so
that `checkRange` can report the errors of all the arguments in its order.
:::

:::readable MojoGrimoire.Check.Phase.rank MojoGrimoire.Check.CheckError.phase
*Definition: the phase of a later error.* The phases come in the order
type, flow, instantiation. A constant index's error is the
instantiation phase's, and a use of an uninitialized or invalidated
value the flow phase's.
:::

:::readable MojoGrimoire.Check.calleeBody MojoGrimoire.Check.instCall MojoGrimoire.Check.destructorOf MojoGrimoire.Check.dropCall
*Definition: calls that instantiate.* A call of $`f` instantiates the
function $`f`, the `__init__` that the struct $`f` declares, or the method
that $`f` names. Destroying a value of a struct calls the destructor it
declares, `__deinit__` or its older name `__del__`, or else the destructor
that Mojo synthesizes, `__del__`; destroying a list or an array calls its elements'. The instantiation phase records each call
(`InstEvent`), and the order of the bodies follows them
(`MojoGrimoire.Check.checkInst`).
:::

:::readable MojoGrimoire.Check.refResult
*Definition: the result of a call.* A call or a method call that returns a
reference, used as a value, gives the value it points to, which must be
implicitly copyable, unless it is used as a reference, while copies are
checked (`copyChecks`). An argument
through the element of an $`\mathsf{Int}` passed to a parameter that the
origin names has no memory origin. Passed to a `mut` or `ref`
parameter, the element is the temporary Mojo passes, so the reference a
call returns points into the temporary, and that parameter's origin is
left out.
Reading the result of a reference-returning call whose origin names
a `var` parameter is a use of the consumed argument. A temporary
passed there has already been destroyed. A statement that leaves the
result unread may still make the call.
:::

:::readable MojoGrimoire.Check.resultCopyLast MojoGrimoire.Check.returnsRef MojoGrimoire.Check.misfitFirst
*Rule: a misfit before a copy.* Where a value of a type is expected, as
an argument, an initial value, a returned value or an index, a call that
returns a reference to a value that is not implicitly copyable reports a
type that does not fit before its copy: Mojo reports that copy
only once the type fits. The call is then checked again by reference, from
the state before it, for its type (`resultCopyLast`), when its callee's
signature says that it may return a reference (`returnsRef`, false for
any expression that is no call): otherwise the check by reference finds
the same error, and a nested index would be checked again at each level. An index's other errors, its other copies
included, come before its misfit, and so do an argument's that
is no place or literal. Any
other value whose check reports an implicit copy, a place or a literal's
element, is checked again without the checks of copies (`copyLast`), so that its misfit comes first, and the copy only when it fits
(`misfitFirst`), as an initial value is checked.
:::

:::readable MojoGrimoire.Check.rejectIntElem MojoGrimoire.Check.plainIndices
*Rule: compound assignment through an `Int` element.* In
`p = p + e`, including `p += e`, an index is plain if it is an integer
constant or a variable. For a lane of a range element, see *Places
through a range subscript*. For other places through an element of
an `Int` with a nonplain index, examine all indices before rejecting
the assignment with `notAList`. A constant index out of the `Int`'s
range also gives `notAList`.

An error belonging to a later phase waits for that phase, unless the
enclosing rule requests every check. A literal of integers with the
wrong length can give `noMatchingInit` for `Int` at instantiation.
Before then, leave this error to the ordinary check of the indices.
For example, `n[[1, 2]][True] += 1` fails with `typeMismatch` on
`True`. With `0` instead, the two-element literal fails when the
assignment is instantiated.
:::

:::readable MojoGrimoire.Check.passIntElem MojoGrimoire.Check.passPlaceArg MojoGrimoire.Check.recheckIntElemArgs MojoGrimoire.Check.recheckIntElemArgs_params_nil MojoGrimoire.Check.recheckIntElemArgs_args_nil MojoGrimoire.Check.recheckIntElemArgs_marks_nil MojoGrimoire.Check.recheckIntElemArgs_place MojoGrimoire.Check.recheckIntElemArgs_other (pin := MojoGrimoire.Check.rangeIndexBase) (pin := MojoGrimoire.Check.requireMutableArg) (pin := MojoGrimoire.Check.intElem) (pin := MojoGrimoire.Check.computedElement) (pin := MojoGrimoire.Check.rangeIndexBase.indexed)
*Rule: a computed element passed `mut` or `ref`.* A range element
passed `mut` gives `immutablePlace` before a type mismatch. Passed
`ref`, it supplies a temporary of the parameter's type. A lane of an
integer passed `mut` or `ref` supplies an initialized temporary.
Match its type before checking the place that receives a `mut`
write-back. A lane of a range element cannot take this write-back.
Any other place is passed at its parameter's
convention (`passPlace`). Once the arguments are checked, a `mut`
temporary whose `Int` a change the call recorded invalidated is rejected
as $`\mathsf{invalidatedReference}`: the re-check takes an argument and
its mark at a time, requiring the `Int` unchanged for a place a `mut`
parameter takes, and beginning the next step for any other argument, and
ends with no parameter, no argument or no mark left.
:::

:::readable MojoGrimoire.Check.passPlace (pin := MojoGrimoire.Check.rangeIndexBase) (pin := MojoGrimoire.Check.requireMutableArg) (pin := MojoGrimoire.Check.rangeIndexBase.indexed)
*Rule: passing a place.* A place passed to a `read` or `ref` parameter
must be initialized and of the parameter's type; one passed `mut` must
also be a place the function may change, before its type is matched:
a `read` parameter `b: Bool` passed to `mut a: Int` is `immutablePlace`.
A range subscript passed `mut` gives the same error.
A place passed `var` or `deinit`
is copied implicitly, and a function copied so, or passed `read`,
converts as any value of its type does. A place passed `mut` or `ref` is
bound, so its type may differ from the parameter's in the names of the
parameters of functions in it, at any depth. No argument may be passed
`out`. A misfit is
reported as the call's fit says.
:::

:::readable MojoGrimoire.Check.typeFirst
*Rule: what a call types first.* Before a call reads its first argument,
a place, the receiver of an in-place method that inference made is typed,
its indices included. A subscript of a struct, which inference makes a
call of its getter, has its index typed against the getter's parameter,
as any subscript's index is, so that an unknown name or a type that does
not fit in it comes before a use of a moved or uninitialized receiver. So does an implicit copy in the index, or of a place it passes to
a `var` parameter, which Mojo reports after the types but before
such a use. An index that is itself a call returning a reference, with
releases around it or not, is typed by reference there, so the value it
points to is not copied. Errors of a later pass do not count there, nor an index with no type there, such as a literal of
$`\mathsf{Int}`s of the wrong length, or of elements that do not fit, which the call reports later. An index that
is a function's name converts to the parameter's type as a name does
(`nameConverts`). Where the subscript is read late (`lateCheck`), neither
the copy nor a function conversion available only to a name counts. Validation's state is left
as it was.
:::

:::readable MojoGrimoire.Check.ArgLoad MojoGrimoire.Check.ArgLoad.borrowedBy
*Definition: how an argument is loaded.* Calls and collection literals retain their operands until load. So do the built-in list methods, which borrow no integer literal. The literal that a subscript assignment assigns is built at once instead, as the value of a declaration is.
An ordinary call borrows an argument passed to a parameter that is neither `var` nor `deinit`, and a one-element literal of $`\mathsf{Int}`s in it is then a borrowed integer literal.
:::

:::readable MojoGrimoire.Check.placeDrops MojoGrimoire.Check.exprDrops MojoGrimoire.Check.exprsDrops
The destruction sites inside an expression include the sites in indexed places, nested operators and operands, including the callee of an indirect call. They identify the ordinary variables that can end on just one path of a logical expression.
:::

```pins
MojoGrimoire.Check.Below 3845292820845849125

MojoGrimoire.Check.lift 16312255200435881585

MojoGrimoire.Check.expect 9247453398846584041

MojoGrimoire.Check.checkTemp 14045333806490787148

MojoGrimoire.Check.lateErrors 13804378650955664163

MojoGrimoire.Check.Phase.rank 9661724467150907106

MojoGrimoire.Check.CheckError.phase 7257160450804327730

MojoGrimoire.Check.calleeBody 2328447951143615790

MojoGrimoire.Check.instCall 16735523814207871652

MojoGrimoire.Check.destructorOf 9711490059350895250

MojoGrimoire.Check.dropCall 3952888851104780886

MojoGrimoire.Check.refResult 13272055008162649339

MojoGrimoire.Check.resultCopyLast 15704486198995545544

MojoGrimoire.Check.returnsRef 13123651325726545039

MojoGrimoire.Check.misfitFirst 4964450364329851020

MojoGrimoire.Check.rejectIntElem 3464767163005517037

MojoGrimoire.Check.plainIndices 12974344958482570456

MojoGrimoire.Check.passIntElem 14818249571147026229

MojoGrimoire.Check.passPlaceArg 4588312053683210571

MojoGrimoire.Check.recheckIntElemArgs 11150486294568989909

MojoGrimoire.Check.recheckIntElemArgs_params_nil 912631571381703530

MojoGrimoire.Check.recheckIntElemArgs_args_nil 1128156529147298916

MojoGrimoire.Check.recheckIntElemArgs_marks_nil 15233932462531907080

MojoGrimoire.Check.recheckIntElemArgs_place 18217619883267225992

MojoGrimoire.Check.recheckIntElemArgs_other 4193861416772239125

MojoGrimoire.Check.passPlace 10710725025330973808

MojoGrimoire.Check.typeFirst 5217489033469170691

MojoGrimoire.Check.ArgLoad 1976052119903615204

MojoGrimoire.Check.placeDrops 224160571696255515

MojoGrimoire.Check.exprDrops 4348940481421368933

MojoGrimoire.Check.exprsDrops 7326167548376719139

MojoGrimoire.Check.ArgLoad.borrowedBy 1196771146880211812

MojoGrimoire.Check.requireMutableArg 7730122465879352033

MojoGrimoire.Check.rangeIndexBase 14057351574673965171

MojoGrimoire.Check.intElem 8638880467822744957

MojoGrimoire.Check.computedElement 17940241038920006570

MojoGrimoire.Check.rangeIndexBase.indexed 3881423975916570915
```
