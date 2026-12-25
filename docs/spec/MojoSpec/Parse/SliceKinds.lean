import VersoManual
import MojoGrimoire.Parse.SliceKinds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Contiguous and strided slices" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.contiguousName MojoGrimoire.Parse.stridedName MojoGrimoire.Parse.sliceKindsSource MojoGrimoire.Parse.withSliceKinds
*Definition: the two types.* A `ContiguousSlice` has a start and an end, and a
`StridedSlice` a step too, which a program can use only through `indices`. Each is
made from three parts, as a `Slice` is, copied implicitly, and written as a `Slice` is. The
third part of a `ContiguousSlice` can only be `None`.
:::

:::readable MojoGrimoire.Parse.ofKind
*Rule: the kind of a written slice.* A slice with a step other than `None` is a
`StridedSlice`, and any other a `ContiguousSlice`, for a getter or a setter that takes one of
these. So `p[1:2]` and `p[1:2:1]` may call two methods.
:::

```pins
MojoGrimoire.Parse.contiguousName 12163912372024235015

MojoGrimoire.Parse.stridedName 16884440254476414245

MojoGrimoire.Parse.sliceKindsSource 895082705868621469

MojoGrimoire.Parse.withSliceKinds 18349206918718121898

MojoGrimoire.Parse.ofKind 355468069240163956
```
