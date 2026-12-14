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

Argument exclusivity applies to locations passed `mut` and to borrows
that count as mutable. A method receiver participates in the same rule.
Passing an `Int` or `Bool` by `read` copies its value.

:::readable MojoGrimoire.Check.Access.canChange MojoGrimoire.Check.Access.asSubscripted MojoGrimoire.Check.canChangeIn MojoGrimoire.Check.placeMutable MojoGrimoire.Check.passedMutable
*Definition: places that may change.* A function may change a place, by
assigning to it or passing it `mut`, unless its variable is a `read` or
`ref` parameter, a loop counter or an immutable reference. A `ref` binding
to a place reached through $`p\,\hat{}` may change it, as Mojo allows,
unless it goes through an element of a place so reached. A
place passes on a reference that may be changed through, as far as Mojo
knows, when it may be changed and is not reached through $`p\,\hat{}`,
which Mojo borrows as a value that cannot be changed. A `ref` parameter,
whose mutability is not known, passes on a reference that Mojo may take as
mutable though it may not be changed (`subscriptsMutable`). A `ref`
parameter can forward a mutable borrow. A locally bound reference retains
that possibility when the conventions of its source allow it. The
rule is a function of the variables in scope (`canChangeIn`).
:::

:::readable MojoGrimoire.Check.passOn
*Definition: mutability through a parameter.* A reference that a callee
returns through a `mut` or `var` parameter may be changed; through a `ref`
parameter, when its argument may be; through a `read` parameter, never.
:::

:::readable MojoGrimoire.Check.lateCall MojoGrimoire.Check.lateArgs MojoGrimoire.Check.locOfAs MojoGrimoire.Check.placeOf MojoGrimoire.Check.originsOf MojoGrimoire.Check.locOf
*Rule: located operands.* A located operand names a location. A place is
one: its origins are the place, or the same place in each origin of the
reference it goes through, and it passes on a mutable reference when its
variable may be changed and it is not reached through `p^`.
A call or a method call that returns a reference is one when every
argument passed to a parameter its origin names, a method's receiver
included, is a located operand in turn: its origins are those arguments'
origins, and it may be changed when each of them passes on a mutable
reference. A call of a name that a variable in scope hides is one, with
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
exclusivity reads a located operand with places passed mutably in place
of those that pass on a mutable reference (`possibleLocation`).
A transfer $`p\,\hat{}` passed to a `var` parameter that the origin names
contributes the place $`p`. A temporary passed to such a parameter
contributes no place in the caller. In particular, when a method copies
a receiver from a list element into a `var self`, a later change to the
list cannot invalidate the reference to the copy.
:::

:::readable MojoGrimoire.Check.calleeOf MojoGrimoire.Check.throughTemp MojoGrimoire.Check.tempOrigin MojoGrimoire.Check.tempArgs
*Rule: references into temporaries.* A located operand may point into a
temporary, which its origins leave out. That is the case for a place
reached through a reference bound to one, for a place through the element
of an $`\mathsf{Int}`, which Mojo passes as a temporary, and for a call
with an origin
argument that is a temporary, or that may point into one in turn: only
the latter when `direct` does not hold. A
reference bound with `ref` remembers it, so that a `return` of one that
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

:::readable MojoGrimoire.Check.Access.subscriptsMutable MojoGrimoire.Check.mayChange MojoGrimoire.Check.subscriptsMutable
*Definition: places passed mutably.* A variable may be changed through,
as far as Mojo can tell, when it may change, or is a `ref` parameter,
whose mutability is a parameter, or a reference bound from one. A place
is passed mutably when its variable may be so changed and it is not
reached through $`p\,\hat{}`: a subscript of it passes it to
`__getitem__` as a mutable `self`, a `ref` parameter or a `ref self`
receiver takes it as passed mutably, and a call changes it so when it is
passed to a `ref` parameter.
:::

:::readable MojoGrimoire.Check.intElem MojoGrimoire.Check.intElemBool MojoGrimoire.Check.intElemBool_var MojoGrimoire.Check.intElemBool_field
*Definition: the element of an $`\mathsf{Int}`.* A place is the element
of an `Int` when its outermost index is into a place of type `Int`: that
is the only shape such a place passed as an argument has, since an element
of an `Int` is an `Int`, which has no fields. A place whose base cannot be
typed is not one, and the checks that need the type report its error. A
variable and a field are not one.
:::

:::readable MojoGrimoire.Check.overlaps MojoGrimoire.Check.placeShape MojoGrimoire.Check.listOf MojoGrimoire.Check.holds MojoGrimoire.Check.PassedLoc MojoGrimoire.Check.PassedLoc.located MojoGrimoire.Check.PassedLoc.immutable MojoGrimoire.Check.possibleLocation MojoGrimoire.Check.lentMutably MojoGrimoire.Check.passedPlace MojoGrimoire.Check.locationArgs MojoGrimoire.Check.shapesOverlap MojoGrimoire.Check.clashes MojoGrimoire.Check.checkExclusive MojoGrimoire.Check.checkExclusive.go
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
an $`\mathsf{Int}`, passed `read` is copied instead. A call is rejected when a location passed `mut`, of
any type, overlaps another location of the same call. A reference, and a
call that returns one, overlaps what its origins overlap: `n(first(xs),
xs)` is rejected when `n` takes its second argument `mut`. A location passed mutably to a `ref`
parameter, including a `ref self` receiver, must also be exclusive. For
example, `pick(r, y, False)` is rejected when `r` may point to `y`,
whether its other origin is a second variable or a temporary. Likewise,
passing a list mutably to `ref` and a reference to one of its elements
by `read` in the same call violates exclusivity. A `ref` parameter can
forward its caller's mutability through a local reference or a returned
reference. A result returned through a `read` parameter is immutable,
even when its argument is a mutable variable.

A reference passed by location to a `read` parameter counts as a mutable
borrow for exclusivity when it has several origins and every one passes
on mutability (`lentMutably`). The rule includes a `read self` receiver.
For example, let `first` read two structs and `pick` return a reference
to either of its two mutable arguments. Then
`first(pick(a, b, True), b)` is rejected even when `pick` chooses `a`.
Binding the result to `r` with `ref` leaves `first(r, b)` rejected too.
With a single origin the reads may overlap, as in `first(same(b), b)`.
The body of `first` may only read either parameter.

A `ref` or `read` argument that borrows a list element mutably does
not clash with an immutable borrow of the whole list, or of a struct
or array that holds it. Neither may be changed during the
call, so `inspect(xs[0], xs)` is accepted when `inspect` takes its first
argument `ref` and its second `read`. An element passed `mut`, and an
element of an array, have no such exemption. The diagnostic names the
place passed, or the first origin of a call returning a reference.
A transfer $`p\,\hat{}` passed to a `var` parameter that the origin names
also counts as $`p` passed mutably.
:::

```pins
MojoGrimoire.Check.Access.canChange 7469965077046620119

MojoGrimoire.Check.Access.asSubscripted 11450229787721886495

MojoGrimoire.Check.canChangeIn 12988190894333886920

MojoGrimoire.Check.placeMutable 3371171494321348050

MojoGrimoire.Check.passedMutable 12971611278006034397

MojoGrimoire.Check.passOn 16211745439690078897

MojoGrimoire.Check.lateCall 16599445480136273061

MojoGrimoire.Check.lateArgs 8131562331719067501

MojoGrimoire.Check.locOfAs 14192769074283152941

MojoGrimoire.Check.placeOf 10555818852741422952

MojoGrimoire.Check.originsOf 17215984468422524851

MojoGrimoire.Check.locOf 4749290519612735949

MojoGrimoire.Check.calleeOf 6219175205636512396

MojoGrimoire.Check.throughTemp 10369752502156919464

MojoGrimoire.Check.tempOrigin 893130602669366816

MojoGrimoire.Check.tempArgs 15669278846314988746

MojoGrimoire.Check.Access.subscriptsMutable 8292349612939885681

MojoGrimoire.Check.mayChange 11514250682501171556

MojoGrimoire.Check.subscriptsMutable 5518912965969336467

MojoGrimoire.Check.intElem 4535823966793857493

MojoGrimoire.Check.intElemBool 9285340699197754221

MojoGrimoire.Check.intElemBool_var 13576921191758782814

MojoGrimoire.Check.intElemBool_field 12219460587641980162

MojoGrimoire.Check.overlaps 10244924588313280190

MojoGrimoire.Check.placeShape 7355523813863953404

MojoGrimoire.Check.listOf 7922427584111691289

MojoGrimoire.Check.holds 403874734969514631

MojoGrimoire.Check.PassedLoc 15664640824884897785

MojoGrimoire.Check.PassedLoc.located 7669964116042173367

MojoGrimoire.Check.PassedLoc.immutable 15423165119742529649

MojoGrimoire.Check.possibleLocation 11200906430888642128

MojoGrimoire.Check.lentMutably 15512504619581374706

MojoGrimoire.Check.passedPlace 17403946165849581784

MojoGrimoire.Check.locationArgs 11953440535674333530

MojoGrimoire.Check.shapesOverlap 10434191539006809805

MojoGrimoire.Check.clashes 3893951793280223762

MojoGrimoire.Check.checkExclusive 17272007371346999297

MojoGrimoire.Check.checkExclusive.go 13233081213372216748
```
