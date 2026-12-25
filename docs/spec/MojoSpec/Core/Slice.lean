import VersoManual
import MojoGrimoire.Core.Slice
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Slices" =>

:::moduleDocs
:::

A slice `p[a:b:c]` is a call of the getter of `p`. The arguments of the
call are the parts of the slice that are written, in order. The name of
the call records which parts are written, and which of them have the type
`None` or $`\mathsf{Optional}[\mathsf{Int}]`. No name that a program writes is such a name.

:::readable MojoGrimoire.Core.SlicePart MojoGrimoire.Core.Slice MojoGrimoire.Core.Slice.parts MojoGrimoire.Core.Slice.written MojoGrimoire.Core.Slice.strided MojoGrimoire.Core.sliceTyName
*Definition: slices.* A slice has three parts: its start, its end and its
step. A part is not written, or written, or written with the type `None`,
or an optional integer, or it is one that no getter takes: a start or an end
that is a list literal or a number of a type other than $`\mathsf{Int}`, or a
step that is an optional integer. The written parts carry the names `start`, `end` and `step`. A
slice is strided when its step is written and does not have the type
`None`. Any other slice is contiguous. A value of the type `Slice` stands for
a strided slice whose three parts are all optional integers.
:::

:::readable MojoGrimoire.Core.SlicePart.mark MojoGrimoire.Core.Slice.marks MojoGrimoire.Core.Slice.name MojoGrimoire.Core.Slice.storeName
*Definition: the names of a slice's calls.* The name of the call that a
slice makes is `__getitem__` followed by the marks of its three parts.
The mark of a part is empty when the part is not written, `i` when it is
written, `n` when it has the type `None`, `o` when it is an optional
integer and `l` when no getter takes it. An assignment to a slice has the name `__setitem__` with the
same marks.
:::

:::readable MojoGrimoire.Core.convertedSlice
*Definition: the conversion of a list to a view.* Where a list is assigned to a variable that holds
a view, the list becomes the slice of its whole, with `None` as its start.
:::

:::readable MojoGrimoire.Core.allSlices MojoGrimoire.Core.sliceOf MojoGrimoire.Core.storeOf MojoGrimoire.Core.sliced MojoGrimoire.Core.getterName
*Definition: the slice of a name.* A method name is the call of a slice,
or an assignment to one, when it is that slice's name. An error that says that no method fits a slice,
or an assignment to one, names `__getitem__`.
:::

:::readable MojoGrimoire.Core.literalShown
*Definition: the list of a literal that a view shows.* An argument that is a
literal where the parameter is a view, as in `f([1, 2])`, is the view of a
list that a hidden variable holds, and this is that variable. Any other
argument shows no literal.
:::

```pins
MojoGrimoire.Core.SlicePart 10032505722946162484

MojoGrimoire.Core.Slice 9812438930739362556

MojoGrimoire.Core.Slice.parts 11195377337567316362

MojoGrimoire.Core.Slice.written 2027472490635547378

MojoGrimoire.Core.Slice.strided 17610131628002155300

MojoGrimoire.Core.SlicePart.mark 5230053046460068984

MojoGrimoire.Core.Slice.marks 1129472186561749541

MojoGrimoire.Core.Slice.name 17393998637841080704

MojoGrimoire.Core.Slice.storeName 13595277179096173063

MojoGrimoire.Core.allSlices 5011157376846443584

MojoGrimoire.Core.sliceOf 10933990489235358526

MojoGrimoire.Core.storeOf 3927404277492696460

MojoGrimoire.Core.sliced 14311611801389036172

MojoGrimoire.Core.getterName 13097324448116498475

MojoGrimoire.Core.literalShown 17729476054590453500

MojoGrimoire.Core.convertedSlice 17295095790918113542

MojoGrimoire.Core.sliceTyName 18329597871653417243

```
