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
or of a quoted literal that are not specified yet, such as `append` or `reserve_bytes`, when called, or when they are not methods, such as
`ASCII_LETTERS`. Such a method named without a call is rejected. The listed members of a
number are outside the subset in any use (`unmodelledNumberMembers`), and so are those of a file or a path
(`unmodelledFileMember`). A bare `__init__` or `__deinit__` on a list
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
one of whose values is a view, unless it is known what both arms show
(`TyEnv.knownViews`).
:::

:::readable MojoGrimoire.Parse.foreignTextMembers MojoGrimoire.Parse.outsideForeignText MojoGrimoire.Parse.foreignTaken MojoGrimoire.Parse.TypedScope.foreignTextOutside
*Definition: texts for C.* A program may keep a text for C, use it where a rule
says what it gives, and pass it to a function that takes one. Any other use of it is
outside the subset, such as one of its methods named without a call.
:::

:::readable MojoGrimoire.Parse.staticOutside
*A static tuple with holes.* A `StaticTuple` made from nothing, or from
another number of values than it has elements, is outside the subset: some
of its elements hold no value.
:::

:::readable MojoGrimoire.Parse.outsideHeldPointer MojoGrimoire.Parse.hidesPointer MojoGrimoire.Parse.outsideAnyPointer MojoGrimoire.Parse.pointsAnywhere MojoGrimoire.Parse.endShows MojoGrimoire.Parse.TyEnv.pointersOutside MojoGrimoire.Parse.TyEnv.pointerArgOutside
*Pointers outside the subset.* A pointer in a tuple or in an optional value is
outside the subset, unless its origin is `MutUntrackedOrigin`,
`ImmUntrackedOrigin` or `ImmStaticOrigin`. So is a pointer with an origin of any value, such as
`MutAnyOrigin`, in a function with a variable whose destruction runs code: each
use of such a pointer keeps every variable in scope alive.
:::

:::readable MojoGrimoire.Parse.viewListOutside MojoGrimoire.Parse.holdsViews MojoGrimoire.Parse.outsideViewList MojoGrimoire.Parse.outsideViewListCopy
*Excluded lists of views.* A list of views comes from `split` or `splitlines`. A list literal
of views, a copy or a transfer of a list of views, and its methods, such as `append` and
`pop`, are outside the subset.
:::

:::readable MojoGrimoire.Parse.outsideTemplate MojoGrimoire.Parse.TypedScope.heldTemplate
A t-string refers to the variables in its holes. A list, a tuple or an
Optional that holds a t-string with a hole other than a literal is outside the
subset, since the variable can change or die while the t-string is held. As an
argument of a call, only one whose hole holds a struct, or shares a
variable with another argument, is outside.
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

:::readable MojoGrimoire.Parse.outsideRepr MojoGrimoire.Parse.outsideBuiltinValue MojoGrimoire.Parse.TypedScope.boundValue MojoGrimoire.Parse.TyEnv.valueRooted MojoGrimoire.Parse.TyEnv.wholeOperand MojoGrimoire.Parse.outsideValueLoop MojoGrimoire.Parse.outsideValueTransfer MojoGrimoire.Parse.TypedScope.methodOutside (pin := MojoGrimoire.Parse.inferSimpleStmt)
*Rule: a field of a call that gives a value.* A field, element or method
can be taken from what any call gives. A call that returns a reference
gives a place. A call that returns a value, a construction, an operator or
a copy gives a value, held in a temporary whose members are places. A
successful `List.index` search supplies fresh storage too. Three accesses
on a value stay outside the subset: one on what `len`, `range`, `iter`,
`next` or a function value gives, or on a copy of a range; a `for ref`
loop over a member of a value; and a transfer `^` of the
value of an operator or a literal. A string literal is a value of its own and none of these. For
a chain of methods each result supplies the receiver type for the next
method. A call that does not resolve, such as one with the wrong number of
arguments or of a method that the receiver lacks, is rejected. The rule
applies to a call used as a place, whatever names a program declares.
:::

```pins
MojoGrimoire.Parse.TypedScope 15954265077330702221

MojoGrimoire.Parse.TypedScope.memberOutside 7716571196477580788

MojoGrimoire.Parse.rangeMemberOutside 756639389577240884

MojoGrimoire.Parse.TypedScope.sliceOutside 8378910655570589739

MojoGrimoire.Parse.refBindingOutside 16101844093419346974

MojoGrimoire.Parse.TyEnv.collectionIndex 5820417421014299265

MojoGrimoire.Check.resolveMethodArgs 2868894479248901823

MojoGrimoire.Parse.collectionApplication 2960108313166383729

MojoGrimoire.Parse.primary 12077509734595052924

MojoGrimoire.Parse.TyEnv.collectionUse 15670677459773245654

MojoGrimoire.Parse.outsideLateView 1206722856853482363

MojoGrimoire.Parse.outsideViewConditional 6782469587755586524

MojoGrimoire.Parse.Place.typedOutside 8248226063307066627

MojoGrimoire.Parse.Expr.typedOutside 952257415100496809

MojoGrimoire.Parse.Expr.listTypedOutside 12500714107396281799

MojoGrimoire.Parse.TyEnv.rangeArgOutside 14012144873535678504

MojoGrimoire.Parse.outsideRepr 9791219797327906668

MojoGrimoire.Parse.outsideBuiltinValue 12097942976663507171

MojoGrimoire.Parse.TypedScope.boundValue 14494475404639789433

MojoGrimoire.Parse.TyEnv.valueRooted 6027825087816157740

MojoGrimoire.Parse.outsideValueLoop 16542123442229789933

MojoGrimoire.Parse.outsideValueTransfer 2676275337418380909

MojoGrimoire.Parse.TypedScope.methodOutside 3703660248172350893

MojoGrimoire.Parse.inferSimpleStmt 13894554225512421962

MojoGrimoire.Parse.outsideHeldPointer 16599037041068301078

MojoGrimoire.Parse.hidesPointer 2584958154764037380

MojoGrimoire.Parse.outsideAnyPointer 17138588052397058979

MojoGrimoire.Parse.pointsAnywhere 6008277531887022620

MojoGrimoire.Parse.endShows 5150095364245875905

MojoGrimoire.Parse.TyEnv.pointersOutside 15565089430614724548

MojoGrimoire.Parse.TyEnv.pointerArgOutside 17539302743482346748

MojoGrimoire.Parse.foreignTextMembers 10833816008588933655

MojoGrimoire.Parse.outsideForeignText 1066798363809315425

MojoGrimoire.Parse.foreignTaken 2209396998078946760

MojoGrimoire.Parse.TypedScope.foreignTextOutside 7949066395535238544

MojoGrimoire.Parse.viewListOutside 4985706770234207561

MojoGrimoire.Parse.holdsViews 7002583954608872122

MojoGrimoire.Parse.outsideViewList 1239325242473434725

MojoGrimoire.Parse.outsideViewListCopy 331845555367959175

MojoGrimoire.Parse.outsideTemplate 3814240925946094434

MojoGrimoire.Parse.TypedScope.heldTemplate 11783815235134433051

MojoGrimoire.Parse.TyEnv.wholeOperand 12537276145151895460

MojoGrimoire.Parse.staticOutside 7632616465781930213
```
