import VersoManual
import MojoGrimoire.Elab.PointerSlots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a pointer keeps alive" =>

:::moduleDocs
:::

A value lives until its last use, and a use of a pointer is a use of every
value that it may point to.

:::readable MojoGrimoire.Elab.originEnv MojoGrimoire.Elab.Slots.pointed MojoGrimoire.Elab.pointedBy MojoGrimoire.Elab.givenPointed MojoGrimoire.Elab.pointeeOrigins MojoGrimoire.Elab.aliasName MojoGrimoire.Elab.Slots.pointers
*Rule: the last use through a pointer.* Each use of a variable that holds a
pointer is a use of all the places that its type names. So a value stays alive
while a pointer to it is used later, as it does for a reference. A pointer has
no destruction of its own. A struct that holds a pointer has one, and each use of
the struct, its destruction among them, is a use of the target too.

A pointer that nothing uses again ends where it is made or assigned. Its end is
a use of the places in its declared type. In

```
var p: Pointer[T, origin_of(a, b)] = Pointer(to=a)
```

`b` is therefore still alive at the declaration, even when `p` is never used.
Making a pointer without an annotation uses only the place that it is made of.
:::

:::readable MojoGrimoire.Elab.makesEmpty
*Rule: an empty value.* An empty list and an `Optional` made of `None` hold no pointer,
so making one uses none of the places that its type names, unless the type is written out with the value, as next.
:::

:::readable MojoGrimoire.Elab.Slots.written MojoGrimoire.Elab.namedPlaces
*Rule: a type that names a variable.* A value may be made with its type written out, and the type may name a variable that
no argument mentions: `V[origin_of(a)](raw=1)`, `V[origin_of(a)].make(1)` or the empty list `List[V[origin_of(a)]]()`.
Giving such a value to a call, as an argument, an operand or a receiver, is a use of `a`, and so is storing it in a
variable, even in one that is never read. In

```
var a = T(1)
print(f(V[origin_of(a)](raw=1)))
print("end")
```

`a` dies when `f` is done. A method whose result names no origin, `V[origin_of(a)].count()`, uses nothing, and neither does
a type given in brackets, `g[V[origin_of(a)]]()`.
:::

:::readable MojoGrimoire.Elab.Slots.inScope MojoGrimoire.Elab.anyHolders MojoGrimoire.Elab.anyPointers MojoGrimoire.Elab.Slots.reach
*Rule: a pointer to any origin.* A pointer with the origin `MutUnsafeAnyOrigin` or
`ImmUnsafeAnyOrigin` may point to every variable in scope. Each `p[]`, and each call that is given a value whose
type names such an origin, is a use of every variable that has a value there, whether it was declared before the pointer or after it. In

```
var a = T(1)
var p: Pointer[T, MutUnsafeAnyOrigin] = Pointer(to=a)
var b = T(2)
print(p[].n)
```

both `a` and `b` live until the last line.
:::

:::readable MojoGrimoire.Elab.openedBy MojoGrimoire.Elab.partOrigin
*Definition: an origin parameter in a result.* A result `ref [o] T`, where a
pointer that the function takes has the origin $`o`, points to what that pointer
points to. So the target of the pointer stays alive while the reference is
used.
:::

:::readable MojoGrimoire.Elab.pointeeSlots
*Rule: the end of a struct that holds a pointer.* To reach the target of `v.p[]`, or an
element of the view `v.s`, the pointer or the view is read from `v` first. When
this is the last use of `v`, `v` is destroyed right after that read, before the
rest of the expression is evaluated. The target lives until its own last use. In

```
print(v.s[0], f())
```

the destructor of `v` runs before `f`.
:::

```pins
MojoGrimoire.Elab.openedBy 11514379642365345973

MojoGrimoire.Elab.partOrigin 9152887431437697268

MojoGrimoire.Elab.originEnv 910893602689847653

MojoGrimoire.Elab.Slots.pointed 14700415703028821235

MojoGrimoire.Elab.pointedBy 16003506035988946217

MojoGrimoire.Elab.givenPointed 15390133923597872578

MojoGrimoire.Elab.pointeeOrigins 13129636970041221122

MojoGrimoire.Elab.Slots.pointers 1240138359878620847

MojoGrimoire.Elab.aliasName 17014450240126534770

MojoGrimoire.Elab.pointeeSlots 4481245468177987030

MojoGrimoire.Elab.makesEmpty 8230193005726520147

MojoGrimoire.Elab.Slots.inScope 13219569700599612155

MojoGrimoire.Elab.anyHolders 11449866133706951046

MojoGrimoire.Elab.Slots.reach 7082563342199549585

MojoGrimoire.Elab.anyPointers 15383435719006770168

MojoGrimoire.Elab.Slots.written 5883113909724197114

MojoGrimoire.Elab.namedPlaces 11880176127555853131
```
