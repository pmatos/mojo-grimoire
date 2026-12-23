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
unless it converts to it (`converts`): a function type as a function
value converts (`fnConverts`), or a quoted literal to `String`.
:::

:::readable MojoGrimoire.Check.misfitPointer (pin := MojoGrimoire.Check.pointerMismatch)
*Rule: a pointer that does not convert.* Where a variable, a place or a result
takes a pointer that does not convert to its type, the error is
`typeMismatch`, or, when only the origins differ and the expected pointer can
only read, an error with no class of its own.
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

:::readable MojoGrimoire.Check.passIntElem MojoGrimoire.Check.passPlaceArg MojoGrimoire.Check.storedBack MojoGrimoire.Check.recheckBack MojoGrimoire.Check.recheckIntElemArgs MojoGrimoire.Check.recheckIntElemArgs_params_nil MojoGrimoire.Check.recheckIntElemArgs_args_nil MojoGrimoire.Check.recheckIntElemArgs_marks_nil MojoGrimoire.Check.recheckIntElemArgs_place MojoGrimoire.Check.recheckIntElemArgs_other (pin := MojoGrimoire.Check.rangeIndexBase) (pin := MojoGrimoire.Check.requireMutableArg) (pin := MojoGrimoire.Check.requireMutableIndices) (pin := MojoGrimoire.Check.intElem) (pin := MojoGrimoire.Check.computedElement) (pin := MojoGrimoire.Check.rangeIndexBase.indexed)
*Rule: a computed element passed `mut` or `ref`.* A range element
passed `mut` gives `immutablePlace` before a type mismatch. Passed
`ref`, it supplies a temporary of the parameter's type. A lane of an
integer passed `mut` or `ref` supplies an initialized temporary.
Match its type before checking the place that receives a `mut`
write-back. A lane of a range element cannot take this write-back.
Any other place is passed at its parameter's
convention (`passPlace`), and must have a literal type where the
parameter takes only a literal (`staticArg`). It is read late with the
places that the index of an element of an `Int` reads, passed `mut` too. Once the arguments are checked, a `mut`
argument stored back, an element of an `Int` or a subscript read late
whose setter stores it (`storedBack`), is checked again, as it is stored
back once the call is done (`recheckBack`). A subscript whose receiver may
not change is rejected now, as $`\mathsf{immutablePlace}`, when its setter
is called, and so is one whose setter takes `mut` an index that it may
not change (`requireMutableIndices`): in `bump(g[d])`, where the setter
of `g` takes its index `mut` and `d` is a `read` parameter, the setter
cannot change `d`. Each place it read when it was passed, which the store back
reads again, must still be readable: one that an argument after it moved,
such as `u` in `eat(n[u.n], u^)`, is a use of an uninitialized value. And
it is rejected as $`\mathsf{invalidatedReference}` when a change the call
recorded invalidated such a place: the `Int`, or a list that its index
reads, so `rlm(xs, n[xs[0]])`, where `rlm` takes `xs` `mut`, is rejected. The
re-check takes an argument and its mark at a time, requiring those places
unchanged for an element of an `Int` that a `mut` parameter takes, and
beginning the next step for an argument that is neither a place nor a
call, with its drops or not, and ends with no parameter, no argument or no mark left.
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
its indices included. This includes the receiver of `s += e` on a String. A subscript of a struct, which inference makes a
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

```pins
MojoGrimoire.Check.Below 15321364149084050162

MojoGrimoire.Check.lift 16312255200435881585

MojoGrimoire.Check.expect 1586272057206032574

MojoGrimoire.Check.checkTemp 14045333806490787148

MojoGrimoire.Check.lateErrors 6813149190120378136

MojoGrimoire.Check.Phase.rank 9661724467150907106

MojoGrimoire.Check.CheckError.phase 7447681040781351921

MojoGrimoire.Check.calleeBody 6510238822461984000

MojoGrimoire.Check.instCall 16735523814207871652

MojoGrimoire.Check.destructorOf 17905913753402010236

MojoGrimoire.Check.dropCall 3952888851104780886

MojoGrimoire.Check.refResult 13272055008162649339

MojoGrimoire.Check.resultCopyLast 14742138941947588887

MojoGrimoire.Check.returnsRef 15931539928674094241

MojoGrimoire.Check.misfitFirst 4964450364329851020

MojoGrimoire.Check.passIntElem 14818249571147026229

MojoGrimoire.Check.passPlaceArg 4213982946252116362

MojoGrimoire.Check.recheckIntElemArgs 11438560072832696836

MojoGrimoire.Check.recheckIntElemArgs_params_nil 912631571381703530

MojoGrimoire.Check.recheckIntElemArgs_args_nil 1128156529147298916

MojoGrimoire.Check.recheckIntElemArgs_marks_nil 15233932462531907080

MojoGrimoire.Check.recheckIntElemArgs_place 12627493560792700517

MojoGrimoire.Check.recheckIntElemArgs_other 5924754153487137861

MojoGrimoire.Check.passPlace 10710725025330973808

MojoGrimoire.Check.typeFirst 12647412992597071983

MojoGrimoire.Check.ArgLoad 1976052119903615204

MojoGrimoire.Check.ArgLoad.borrowedBy 1196771146880211812

MojoGrimoire.Check.requireMutableArg 2657344518700875863

MojoGrimoire.Check.rangeIndexBase 17347410196062887249

MojoGrimoire.Check.intElem 10813621777029073626

MojoGrimoire.Check.computedElement 13083401612233211861

MojoGrimoire.Check.rangeIndexBase.indexed 14767458471996233956

MojoGrimoire.Check.storedBack 11414149265093893214

MojoGrimoire.Check.recheckBack 8902973067337520831

MojoGrimoire.Check.requireMutableIndices 14578907257054820558

MojoGrimoire.Check.misfitPointer 0

MojoGrimoire.Check.pointerMismatch 0
```
