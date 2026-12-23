import VersoManual
import MojoGrimoire.Check.Loc
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Loc`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Located operands: readable blocks" =>

:::moduleDocs
:::

Located operands: the expressions that name a location, which an argument
passed by reference passes as it is, without copying it.

A located operand is a place, or a call of a function or a method that
returns a reference, whose origin arguments are located operands in turn:
`len(first(xs))` and `first(first(xs))` read `xs` where it is. A call of
a name that a variable in scope hides is one with no origins, so that
checking it as a call rejects it. Its origins
are the places it may point into: the place itself, or the same place in
each origin of the reference it starts from, or the origins of the arguments
that a call passes to the parameters its origin names, the receiver of a
method among them. It may be changed through when its place may be, or,
for a call, when each origin argument passes on a mutable reference. A
place reached through `q^` passes on an immutable one: Mojo borrows
it as a value that cannot be changed.
An origin argument may be a temporary, which Mojo keeps alive as
long as the reference: it is left out of the origins, and the
reference may not be changed through it. A `return` rejects it as
$`\mathsf{escapingReference}` (`MojoGrimoire.Check.refReturn`);
a place's index names it. A subscript that Mojo reads late is such a
temporary too: its getter fills a hidden variable when the operand is
read, and the reference points into it.

Argument exclusivity applies to locations passed `mut`: every other
borrow, `ref` included, is immutable. A method receiver participates in
the same rule.
Passing an `Int` or `Bool` by `read` copies its value.

:::readable MojoGrimoire.Check.Access.canEnd
An element taken from a consumed list may itself be moved or destroyed.
Its binding still cannot be assigned to or passed by `mut`.
:::

:::readable MojoGrimoire.Check.Access.canChange MojoGrimoire.Check.canChangeIn MojoGrimoire.Check.placeMutable MojoGrimoire.Check.passedMutable
*Definition: places that may change.* A function may change a place, by
assigning to it or passing it `mut`, unless its variable is a `read` or
`ref` parameter, a loop counter or an immutable reference. A `ref` binding
to a place reached through $`p\,\hat{}` may change it, as Mojo allows,
unless it goes through an element of a place so reached. A
place passes on a reference that may be changed through, as far as Mojo
knows, when it may be changed and is not reached through $`p\,\hat{}`,
which Mojo borrows as a value that cannot be changed. A `ref` parameter
promises read-only access, so it passes on no such reference. The rule
is a function of the variables in scope (`canChangeIn`).
:::

:::readable MojoGrimoire.Check.passOn
*Definition: mutability through a parameter.* A reference that a callee
returns through a `mut` or `var` parameter may be changed; through a `ref`
parameter, when its argument may be; through a `read` parameter, never.
:::

:::readable MojoGrimoire.Check.lateCall MojoGrimoire.Check.lateArgs MojoGrimoire.Check.locOfAs MojoGrimoire.Check.placeOf MojoGrimoire.Check.originsOf MojoGrimoire.Check.locOf MojoGrimoire.Check.calledOn
*Rule: located operands.* A located operand names a location. A place is
one: its origins are the place, or the same place in each origin of the
reference it goes through, and it passes on a mutable reference when its
variable may be changed and it is not reached through `p^`.
A call or a method call that returns a reference is one when every
argument passed to a parameter its origin names, a method's receiver
included, is a located operand in turn: its origins are those arguments'
origins, and it may be changed when each of them passes on a mutable
reference. A borrowed list iterator copied from an array retains the origin
of the underlying list. A reference to the array element still needs the
array storage itself. A call of a name that a variable in scope hides is one, with
no origins and immutable, so that checking it as a call rejects it. Nothing else is one.
An origin argument through the element of an $`\mathsf{Int}` is left out
as a temporary is; the place an expression is, `placeOf`, tells that
without locating it.

An origin argument that is not a located operand, a temporary, is left
out instead: the call's origins are those of its other origin
arguments, and it may not be changed through, as Mojo keeps the
temporary alive as long as the reference. This is how validation
reads a located operand (`locOf`). Strictly, for a `return`, such a call
is no located operand. A place's index names its temporaries too, so an
origin argument in one is located like any other. A subscript that Mojo reads late is never left
out, nor a call that returns a reference with one among its origin
arguments, at any depth (`lateCall`), for the same reason. Argument
exclusivity and the changes a call makes read a located operand the same
way.
A transfer $`p\,\hat{}` passed to a `var` parameter that the origin names
contributes the place $`p`. A temporary passed to such a parameter
contributes no place in the caller. In particular, when a method copies
a receiver from a list element into a `var self`, a later change to the
list cannot invalidate the reference to the copy.
A reference that a method of an optional value returns points into what the
value holds, as a reference to an element of a list does.
:::

:::readable MojoGrimoire.Check.calleeOf MojoGrimoire.Check.throughTemp MojoGrimoire.Check.tempOrigin MojoGrimoire.Check.tempArgs (pin := MojoGrimoire.Check.intElemBool) (pin := MojoGrimoire.Check.rangeIndexed) (pin := MojoGrimoire.Check.rangeIndexBase) (pin := MojoGrimoire.Check.rangeIndexBase.indexed)
*Rule: references into temporaries.* A located operand may point into a
temporary, which its origins leave out. That is the case for a place
reached through a reference bound to one, for a place through the element
of an $`\mathsf{Int}`, which Mojo passes as a temporary, and for a call
with an origin
argument that is a temporary, or that may point into one in turn.
A range element and its lanes supply fresh temporaries. For a call
as an expression statement, only a reference already bound to such
a temporary counts. A reference bound with `ref` remembers it, so
that a `return` of one that
may is $`\mathsf{escapingReference}`, as Mojo reports it. The
check comes after the type comparison, with the origins that do not stay
within the function's own. A `return` of a call whose origin argument is
itself a temporary locates no operand, and is
$`\mathsf{escapingReference}`, once the result type is compared, as Mojo
reports it. The name of the callee is what `notAPlace` reports where a
`ref` binding or an expression statement needs a location
(`calleeOf`).
A temporary passed to a `var` parameter is consumed at the call.
Even when a receiver is itself a reference to a temporary, a copy
passed to `var self` is separate from the borrowed value.
The rules for a returned reference into that argument are in the
section on a `var` parameter in an origin.
:::

:::readable MojoGrimoire.Check.placeShapesOr MojoGrimoire.Check.originPlaces MojoGrimoire.Check.argPlaces MojoGrimoire.Check.refShapes (pin := MojoGrimoire.Check.computedElement) (pin := MojoGrimoire.Check.intElemBool)
*Definition: what a reference points to.* An operand points into places
as written: a place into itself, and a call that returns a reference into
the places that its origin arguments point into, a `var` one only when it
transfers a place. A transfer $`p\verb|^|` passed to another origin
parameter, or bound as a reference, is a borrow of $`p` and points into
it. A temporary, another transfer, an integer lane and a range element
point into nothing. A
reference is taken as its origin itself: a place below it has the same
path in the origin, by name, whatever part of the origin the callee
returns, so `l.xs[0]` with `ref l = f(w)` is a list element of `w`
reached by `.xs`, and keeps the types of `l`'s own steps. The shapes an
operand points to are those of these places; a place that cannot be
typed stands for its whole variable.
:::

:::readable MojoGrimoire.Check.intElem MojoGrimoire.Check.intElemBool MojoGrimoire.Check.intElemBool_var MojoGrimoire.Check.intElemBool_field MojoGrimoire.Check.computedElement
*Definition: a computed element.* A final index into an `Int` or a
range gives a temporary. Neither its lane nor its range element gives
a reference into the receiver. A variable, a field and a place whose
base has no type fall outside this rule. The checks that need the type
report its error.
:::

:::readable MojoGrimoire.Check.overlaps MojoGrimoire.Check.placeShape MojoGrimoire.Check.PassedLoc MojoGrimoire.Check.PassedLoc.located MojoGrimoire.Check.passedPlace MojoGrimoire.Check.locationArgs MojoGrimoire.Check.shapesOverlap MojoGrimoire.Check.clashes MojoGrimoire.Check.checkExclusive MojoGrimoire.Check.checkExclusive.go
*Rule: argument exclusivity.* Two places overlap when they have the same
variable and one path is a prefix of the other, where every element of a
list or an array is one step: `a[0]` and `a[1]` overlap, `a[0].w` and
`a[1].k` do not. A place whose type is unknown overlaps by its fields
before its first subscript. The arguments of a call
that are passed as locations are the located operands whose parameters
are `read`, `mut` or `ref`, and the receiver of a method unless it is
passed by value, to a `var self` or as a value used by value to a `read
self`, except a receiver $`q\,\hat{}` that a `var self` consumes, which
counts as $`q` passed `mut`; a value used by value (`byValueIn`), such as
an $`\mathsf{Int}`, passed `read` is copied instead, and so is an element
of an $`\mathsf{Int}` passed `mut` or `ref`, marked or not. A call is rejected when a location passed `mut`, of
any type, overlaps another location of the same call. A reference, and a
call that returns one, overlaps what its origins overlap: `n(first(xs),
xs)` is rejected when `n` takes its second argument `mut`. A place
reached through a reference that a call returned may be any part of its
origins (`stepRests`): with `l = f(w)`, where `f` returns a part of `w`,
`two(l.xs, w.b.xs)` is rejected when `two` takes both arguments `mut`,
since `l.xs` may be `w.b.xs`. Any other
borrow, to a `ref` or a `read` parameter or receiver, is immutable, and
two immutable borrows may overlap: `pick(r, y, False)` is accepted when
`pick` takes both arguments `ref` and `r` may point to `y`, and so is a
list passed `ref` beside a reference to one of its elements passed by
`read`. A reference with several origins passed by `read` is immutable
too: `first(pick(a, b, True), b)` is accepted. An element passed `mut`
beside its list passed by `ref` or `read` clashes, as their places
overlap. The diagnostic names the place passed, or the first origin of a
call returning a reference.
A transfer $`p\,\hat{}` passed to a `var` parameter that the origin names
also counts as $`p` passed mutably.
A view passed to a parameter passes the elements that it shows, `mut` when
it can change them, whatever the convention of the parameter.
:::

```pins
MojoGrimoire.Check.Access.canEnd 11411278428742293457

MojoGrimoire.Check.Access.canChange 498579317090690945

MojoGrimoire.Check.canChangeIn 12988190894333886920

MojoGrimoire.Check.placeMutable 3371171494321348050

MojoGrimoire.Check.passedMutable 12971611278006034397

MojoGrimoire.Check.passOn 16211745439690078897

MojoGrimoire.Check.lateCall 2540921189180691002

MojoGrimoire.Check.lateArgs 8131562331719067501

MojoGrimoire.Check.locOfAs 1269710288433249904

MojoGrimoire.Check.placeOf 4541486101540001024

MojoGrimoire.Check.originsOf 15828641809347601959

MojoGrimoire.Check.locOf 4749290519612735949

MojoGrimoire.Check.calleeOf 6373216470213911699

MojoGrimoire.Check.throughTemp 4361449554771657472

MojoGrimoire.Check.tempOrigin 7983614107390080978

MojoGrimoire.Check.tempArgs 15669278846314988746

MojoGrimoire.Check.intElem 10813621777029073626

MojoGrimoire.Check.intElemBool 9285340699197754221

MojoGrimoire.Check.intElemBool_var 13576921191758782814

MojoGrimoire.Check.intElemBool_field 12219460587641980162

MojoGrimoire.Check.overlaps 10244924588313280190

MojoGrimoire.Check.placeShape 7355523813863953404

MojoGrimoire.Check.PassedLoc 3377344548575734829

MojoGrimoire.Check.PassedLoc.located 7669964116042173367

MojoGrimoire.Check.passedPlace 1777500534570349003

MojoGrimoire.Check.locationArgs 880096076958029998

MojoGrimoire.Check.shapesOverlap 16177482885940651296

MojoGrimoire.Check.clashes 1486269798824535911

MojoGrimoire.Check.checkExclusive 3008851104848181672

MojoGrimoire.Check.checkExclusive.go 14721679460239271466

MojoGrimoire.Check.placeShapesOr 14582506379665698508

MojoGrimoire.Check.refShapes 2920758451438179096

MojoGrimoire.Check.originPlaces 15008497115896961214

MojoGrimoire.Check.argPlaces 5500810559401802804

MojoGrimoire.Check.rangeIndexed 2834710257749250333

MojoGrimoire.Check.rangeIndexBase 17347410196062887249

MojoGrimoire.Check.rangeIndexBase.indexed 14767458471996233956

MojoGrimoire.Check.computedElement 13083401612233211861

MojoGrimoire.Check.calledOn 10694812290943885618
```
