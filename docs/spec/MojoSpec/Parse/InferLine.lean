import VersoManual
import MojoGrimoire.Parse.InferLine
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "One statement in its block" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.inferWrites
*Rule: a write in its block.* A statement that unpacks a tuple comes first,
then an assignment to a slice, as *Slices of structs, and lists indexed by a
Slice* says, then any other write.
:::

:::readable MojoGrimoire.Parse.BodyScope
*Definition: the scope of a body.* The statements of a function are read
with its program, the type that it returns and its `out` parameter, if that
is its result. The scope says too whether the targets of an unpacking
assignment keep the values of their indices already.
:::

:::readable MojoGrimoire.Parse.offsetTarget MojoGrimoire.Parse.heldTarget MojoGrimoire.Parse.bindPointed MojoGrimoire.Parse.bindTargets MojoGrimoire.Parse.bindWrites
*Rule: a destination in its block.* The values that a write saves before
it runs, as *Destinations of writes* says, are declared in order in the
block of the write, each in scope for the next and for the write. The
element that `p op= e` reads through a getter, to write it through a
setter, is read after the value (`lateStore`). The target of a pointer is found
first, once (`bindPointed`): `q()[].n += 1` calls `q` once. The offset in
`p[unsafe_offset=i] = e` is read before `e` in the same way (`offsetTarget`), so
an `e` that changes `i` still writes where the pointer led before. In
`v.s[i] = e`, where `v.s` holds a view, the calls in `i` run, then the view is read
(`heldTarget`), then `e` runs, and the write needs `v` no more. The view that `f()` returns in
`f()[i] = e` is read first too. A value that
is saved too is made after them.
:::

:::readable MojoGrimoire.Parse.returnedHeld MojoGrimoire.Parse.BodyScope.returned
*Rule: a returned value.* In a function whose result is an `out` parameter,
`return e` initializes the parameter with `e` and then exits. A bare name in
a `return` that spells the parameter is rejected, even when a variable of an
inner block shadows it. A returned view with an origin parameter in its type
is the view itself, and a function may return a reference to it, `ref [x] T`.
:::

:::readable MojoGrimoire.Parse.BodyScope.inferLine MojoGrimoire.Parse.BodyScope.inferAlone
*Definition: a statement without a block.* A statement that takes a tuple
apart and one that writes stand for several statements, each in the scope of
those before it. A place alone stands for what runs to name it, as the
section on statements that only name a place says. One that gives a variable
`f(e^*)^` stands for the lines of the section on transfers of whole values. A bare `return` in a function
with the result `NoneType` gives its one value. In a chain, the
places of the targets are found around the indices and before the value, as the section on
its places says. Any other statement stands for itself.
:::

```pins
MojoGrimoire.Parse.inferWrites 3792576760452086928

MojoGrimoire.Parse.offsetTarget 1420825432373076744

MojoGrimoire.Parse.bindPointed 14727410789414862793

MojoGrimoire.Parse.BodyScope 2867947178542042326

MojoGrimoire.Parse.bindTargets 5628596798465479353

MojoGrimoire.Parse.BodyScope.returned 2008637586353391402

MojoGrimoire.Parse.BodyScope.inferLine 4644886587000929954

MojoGrimoire.Parse.bindWrites 16273566265606892049

MojoGrimoire.Parse.heldTarget 16809057511782163994

MojoGrimoire.Parse.returnedHeld 15855823992743703137

MojoGrimoire.Parse.BodyScope.inferAlone 6901673214085909099
```
