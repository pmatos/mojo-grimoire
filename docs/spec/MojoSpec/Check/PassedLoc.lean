import VersoManual
import MojoGrimoire.Check.PassedLoc
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Argument exclusivity" =>

:::moduleDocs
:::

A call that changes a place must be the only one that reaches it: no other
argument of the call may lead to the same place.

:::readable MojoGrimoire.Check.overlaps MojoGrimoire.Check.placeShape MojoGrimoire.Check.PassedLoc MojoGrimoire.Check.PassedLoc.passedTo MojoGrimoire.Check.PassedLoc.located MojoGrimoire.Check.passedPlace MojoGrimoire.Check.heldPairs MojoGrimoire.Check.pointerLocs MojoGrimoire.Check.pointedLocs MojoGrimoire.Check.shapesOverlap MojoGrimoire.Check.clashes MojoGrimoire.Check.checkExclusive MojoGrimoire.Check.checkExclusive.go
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
overlap. All that the cases of one `union` hold counts as one place. The
diagnostic names the place passed, or the first origin of a
call returning a reference.
A transfer $`p\,\hat{}` passed to a `var` parameter that the origin names
also counts as $`p` passed mutably.
The pointers among the arguments count with their targets, whatever holds the
pointers (`pointerLocs`). A target counts as passed `mut` when the pointer and
the type of the parameter let the call change it. So `f(p, q)` is rejected when
$`p` and $`q` may point to one variable and can change it. The pointers in a list or an array count too, so
`xs == xs` and `p in xs` are rejected for a list `xs` of pointers that can change what $`p` points to. The methods
that only look at the pointers (`looksOnly`), such as `append`, take $`p` all the same.
So does `d[k] = p` for a dictionary `d` of such pointers, which only stores $`p` (`storesValue`).
What a pointer that a call gives points to must stay valid until the operation
that takes the pointer starts (`pointedLocs`): `f(Pointer(to=xs[0]), grow(xs))`
is rejected when `grow` appends to `xs`. For a field of each element that a loop visits, the list is what must stay valid.
A view passed to a parameter passes the elements that it shows, `mut` when
it can change them, whatever the convention of the parameter.
A call of a closure, and no other, passes what the closure refers to. A variable and a pointer to that same variable may both be among
that, but not a list that the closure changes and a pointer to an element of the list:
```
var a: List[Int] = [3, 4]
var t = Pointer(to=a)

def c() {mut}:
    t[].append(1)
    a.append(2)

c()
print(a)  # [3, 4, 1, 2]
```
With `Pointer(to=a[0])` in the place of `Pointer(to=a)` the call `c()` is rejected.
:::

```pins
MojoGrimoire.Check.overlaps 1924291050708994524

MojoGrimoire.Check.placeShape 15021692912936794311

MojoGrimoire.Check.PassedLoc 9793454830181535268

MojoGrimoire.Check.PassedLoc.located 16605278430700184498

MojoGrimoire.Check.passedPlace 3385198060159772795

MojoGrimoire.Check.shapesOverlap 7776769054144881637

MojoGrimoire.Check.clashes 1074855191798644204

MojoGrimoire.Check.checkExclusive 4999431548155915247

MojoGrimoire.Check.checkExclusive.go 7114829098006719679

MojoGrimoire.Check.pointerLocs 8686466938300117728

MojoGrimoire.Check.pointedLocs 12124662986114482922

MojoGrimoire.Check.heldPairs 5029214051279775685


MojoGrimoire.Check.PassedLoc.passedTo 15087350738164273069
```
