import VersoManual
import MojoGrimoire.Parse.SliceChoice
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type that a written slice takes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.slicePart? MojoGrimoire.Parse.writtenSlice? MojoGrimoire.Parse.withValue MojoGrimoire.Parse.madeSlice MojoGrimoire.Parse.takesKinds
*Definition: a written slice.* `a:b:c` makes a value from its three parts, each `None` when
it is left out. It is a `Slice`, or one of the two other types when a getter or a setter
takes one of these. A slice may be given by keyword, as in `q[s=a:b]`.
:::

:::readable MojoGrimoire.Parse.isSliceIndex MojoGrimoire.Parse.evaluatedIndices
*Rule: slices that no method takes.* When the indices of a subscript fit no method, a slice among them counts as
the parts of it that are written, in their order: an error in one of these comes before that of the subscript.
:::

:::readable MojoGrimoire.Parse.Callee.takesIndices MojoGrimoire.Parse.chooseSlices
*Rule: the type of a written slice.* A slice without a step may be a `Slice` or a
`ContiguousSlice`, and one with a step a `Slice` or a `StridedSlice`. It takes the types with
which a getter fits all the indices of the subscript, or a setter all the indices and the
value. If more than one choice of types fits, as with a getter for a `Slice` beside one for
a `ContiguousSlice`, the subscript is `ambiguousCall`. If none fits, a slice without a step
is `noMatchingInit` where only a `StridedSlice` is taken, and any other is `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.indexCallees MojoGrimoire.Parse.slicesFor MojoGrimoire.Parse.sliceSubscript? MojoGrimoire.Parse.sliceTarget MojoGrimoire.Parse.slicesApart MojoGrimoire.Parse.storedSlices
*Rule: slices among the indices.* A slice is an index as any other: it binds to a parameter of
the getter or the setter, by its position or by its name, and chooses among several of them.
So a struct may have one `__getitem__` for an `Int` and another for a `Slice`. The setter
may take another type of slice than the getter: each of the two gets the one that it takes.
:::

```pins
MojoGrimoire.Parse.slicePart? 7910016034908695950

MojoGrimoire.Parse.writtenSlice? 8231262845463628214

MojoGrimoire.Parse.withValue 5826206518463654001

MojoGrimoire.Parse.madeSlice 1137829001857490257

MojoGrimoire.Parse.takesKinds 2177202528409955940

MojoGrimoire.Parse.Callee.takesIndices 16791812662539978842

MojoGrimoire.Parse.chooseSlices 13630447625716668228

MojoGrimoire.Parse.indexCallees 4217994273550387764

MojoGrimoire.Parse.slicesFor 16967417096651653492

MojoGrimoire.Parse.sliceSubscript? 3087935406864576027

MojoGrimoire.Parse.sliceTarget 11053416760531543399

MojoGrimoire.Parse.slicesApart 17703992322156792022

MojoGrimoire.Parse.storedSlices 1890227624287608828

MojoGrimoire.Parse.isSliceIndex 6521140111082153897

MojoGrimoire.Parse.evaluatedIndices 2747365216188009243
```
