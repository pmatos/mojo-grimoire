import VersoManual
import MojoGrimoire.Parse.OutsideExpressions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members and calls that the types find" =>

:::moduleDocs
:::

Which members and calls are outside the subset depends on types.
The exclusions cover compile-time members, certain members of lists
and arrays and slices not yet specified. Each expression
is inferred from the types of the variables in scope.
Inference gives the type of a member's receiver and the method
that an operator, a subscript, a test, a call of a value, a
construction or $`p \mathrel{+}= e` calls.

:::readable MojoGrimoire.Parse.TypedScope MojoGrimoire.Parse.TypedScope.memberOutside (pin := MojoGrimoire.Parse.rangeMemberOutside)
*Excluded members.* A compile-time member of any value is outside
the subset, whether read, assigned or called. So are the listed
members of a list, an array or a range, and the members of a String
or of a quoted literal that are not specified yet, such as `find` or
`strip`, when called, or when they are not methods, such as
`ASCII_LETTERS`. Such a method named without a call is rejected. The listed members of a
number are outside the subset in any use (`unmodelledNumberMembers`). A bare `__init__` or `__deinit__` on a list
is outside the subset except as the target of an assignment.
A list’s `byte_length` is defined when called on a list whose element type
has a layout. Only then does the name carry the element size
(`sizedMethodName`). Other uses of this name on a list are outside the subset.
The inferred receiver type tells them apart from a struct's own field
or method of the same name. When inference gives no receiver type,
the member stays in the subset. A struct's static method called through
a value, `x.m(…)`, is outside the subset: Mojo evaluates `x` and then
calls the method without it.
:::

:::readable MojoGrimoire.Parse.TypedScope.sliceOutside MojoGrimoire.Parse.refBindingOutside (pin := MojoGrimoire.Parse.TyEnv.collectionIndex) (pin := MojoGrimoire.Check.resolveMethodArgs) (pin := MojoGrimoire.Parse.collectionApplication) (pin := MojoGrimoire.Parse.primary) (pin := MojoGrimoire.Parse.TyEnv.collectionUse)
*Definition: slices outside the subset.* A slice of a user-defined struct
that declares `__getitem__` is outside the subset. A $`\mathsf{Bool}`, a struct with no getter
and an undeclared variable have errors of their own. Slicing a range
gives `typeMismatch`, even in a reference binding. String slices
also have their own diagnostics. A contiguous slice needs an explicit
unit and a strided slice fits no getter. Slices of other values lie
outside the subset. So does a `ref` bound to a strided
list slice.
If `var List` binds a range, the brackets in `List[i]()` and in an
annotation such as `List[Int]` denote a subscript. Its index is checked.
:::

:::readable MojoGrimoire.Parse.outsideLateView MojoGrimoire.Parse.outsideViewConditional
*Views outside the subset.* A variable that holds a view and is declared
with no initial value is outside the subset, since nothing in its
declaration tells which elements it may show. So is a conditional expression
one of whose values is a view.
:::

:::readable MojoGrimoire.Parse.outsideHeldPointer MojoGrimoire.Parse.hidesPointer MojoGrimoire.Parse.outsideAnyPointer MojoGrimoire.Parse.pointsAnywhere MojoGrimoire.Parse.endShows MojoGrimoire.Parse.TyEnv.pointersOutside MojoGrimoire.Parse.TyEnv.pointerArgOutside
*Pointers outside the subset.* A pointer in a tuple or in an optional value is
outside the subset. So is a pointer with an origin of any value, such as
`MutAnyOrigin`, in a function with a variable whose destruction runs code: each
use of such a pointer keeps every variable in scope alive.
:::

:::readable MojoGrimoire.Parse.Place.typedOutside MojoGrimoire.Parse.Expr.typedOutside MojoGrimoire.Parse.Expr.listTypedOutside (pin := MojoGrimoire.Parse.TyEnv.rangeArgOutside)
*Definition: in an expression.* The first such construct
in an inferred expression is found in the order of its text: in a field
of a place, a subscript of a struct, whose getter it calls, a call, a
method, a slice, and the operands and elements within. A member of a
quoted literal is that of its literal type.
Each argument is examined with its parameter
before the next one. Calling a compile-time flag on a String
also lies outside the subset, and so does a call of a number type with
several values (`numberCallOutside`).
When $`e` gives a range and the annotation names the overloaded
function, `var r: range = e` and passing $`e` to a parameter annotated
with `range` lie outside the subset. A variable, parameter,
struct or function named `range` hides the standard library's name.
An access on a copied range, such as `r.copy().end` or `iter(r).curr`,
has a call as its receiver even when the copy has been given a temporary name.
:::

:::readable MojoGrimoire.Parse.outsideRepr MojoGrimoire.Parse.outsideBuiltinValue MojoGrimoire.Parse.TypedScope.boundValue MojoGrimoire.Parse.TyEnv.valueRooted MojoGrimoire.Parse.outsideValueLoop MojoGrimoire.Parse.outsideValueTransfer MojoGrimoire.Parse.TypedScope.methodOutside (pin := MojoGrimoire.Parse.inferSimpleStmt)
*Rule: a field of a call that gives a value.* A field, element or method
can be taken from what any call gives. A call that returns a reference
gives a place. A call that returns a value, a construction, an operator or
a copy gives a value, held in a temporary whose members are places. A
successful `List.index` search supplies fresh storage too. Three accesses
on a value stay outside the subset: one on what `len`, `range`, `iter`,
`next` or a function value gives, or on a copy of a range; a `for ref`
loop over a member of a value; and a transfer `^` out of a member of a
value. A string literal is a value of its own and none of these. For
a chain of methods each result supplies the receiver type for the next
method. A call that does not resolve, such as one with the wrong number of
arguments or of a method that the receiver lacks, is rejected. The rule
applies to a call used as a place, whatever names a program declares.
:::

```pins
MojoGrimoire.Parse.TypedScope 15954265077330702221

MojoGrimoire.Parse.TypedScope.memberOutside 10312993494177185080

MojoGrimoire.Parse.rangeMemberOutside 11866424189011891957

MojoGrimoire.Parse.TypedScope.sliceOutside 14686893066782511832

MojoGrimoire.Parse.refBindingOutside 11047147489091247033

MojoGrimoire.Parse.TyEnv.collectionIndex 4535938125501847587

MojoGrimoire.Check.resolveMethodArgs 15608647215805370715

MojoGrimoire.Parse.collectionApplication 7835032355407247651

MojoGrimoire.Parse.primary 5842738856503990214

MojoGrimoire.Parse.TyEnv.collectionUse 8255113053562884967

MojoGrimoire.Parse.outsideLateView 7277787022111926541

MojoGrimoire.Parse.outsideViewConditional 9171627261118304731

MojoGrimoire.Parse.Place.typedOutside 5891792217736778597

MojoGrimoire.Parse.Expr.typedOutside 15609320162285617847

MojoGrimoire.Parse.Expr.listTypedOutside 6261501055058734804

MojoGrimoire.Parse.TyEnv.rangeArgOutside 17753911304516521385

MojoGrimoire.Parse.outsideRepr 581082898394499281

MojoGrimoire.Parse.outsideBuiltinValue 10254208960768115515

MojoGrimoire.Parse.TypedScope.boundValue 16816727510331361418

MojoGrimoire.Parse.TyEnv.valueRooted 9341719158559929779

MojoGrimoire.Parse.outsideValueLoop 9189926254518823423

MojoGrimoire.Parse.outsideValueTransfer 7102121154704917826

MojoGrimoire.Parse.TypedScope.methodOutside 6833120308174806254

MojoGrimoire.Parse.inferSimpleStmt 7975002785058741337

MojoGrimoire.Parse.outsideHeldPointer 0

MojoGrimoire.Parse.hidesPointer 0

MojoGrimoire.Parse.outsideAnyPointer 0

MojoGrimoire.Parse.pointsAnywhere 0

MojoGrimoire.Parse.endShows 0

MojoGrimoire.Parse.TyEnv.pointersOutside 0

MojoGrimoire.Parse.TyEnv.pointerArgOutside 0
```
