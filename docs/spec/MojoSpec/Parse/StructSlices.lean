import VersoManual
import MojoGrimoire.Parse.StructSlices
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Slices of structs, and lists indexed by a Slice" =>

:::moduleDocs
:::

A struct decides what a slice of its values means. A slice `p[a:b:c]` of one
passes a new `Slice` to the same `__getitem__` or `__setitem__` that the
subscript `p[Slice(a, b, c)]` calls.

:::readable MojoGrimoire.Parse.takesSlice MojoGrimoire.Parse.TyEnv.structSlice
*Definition: a slice of a struct.* The parts are evaluated in order, then
passed as one `Slice` to the getter of the struct. A struct with a setter
and no getter has no such slice. Each part must be omitted, an $`\mathsf{Int}` or an
optional $`\mathsf{Int}`; a slice with another part fits no parameter.
:::

:::readable MojoGrimoire.Parse.heldSlice MojoGrimoire.Parse.heldParts MojoGrimoire.Parse.slicedBy MojoGrimoire.Parse.TyEnv.listSlice
*Definition: a list indexed by a `Slice`.* When $`s` is a `Slice`, `xs[s]` is
the strided slice of the list with the parts that $`s` holds, whether or not
it holds a step. So it is a new list and never a view.
:::

:::readable MojoGrimoire.Parse.sliceWrite
*Definition: assigning to a slice.* An assignment to a slice of a struct,
plain or augmented, is one to the element that the `Slice` of its parts
names, so it calls the setter, and an augmented one the getter before it. An
assignment to a slice of any other value is not valid, and the assigned value
takes no part in the error that it reports.
:::

```pins
MojoGrimoire.Parse.takesSlice 5646628045404516577

MojoGrimoire.Parse.TyEnv.structSlice 12205034813837189344

MojoGrimoire.Parse.heldSlice 16106513179348694516

MojoGrimoire.Parse.heldParts 4814241544305799288

MojoGrimoire.Parse.slicedBy 5639068206457211651

MojoGrimoire.Parse.TyEnv.listSlice 8104824110613996980

MojoGrimoire.Parse.sliceWrite 13500971367657831104
```
