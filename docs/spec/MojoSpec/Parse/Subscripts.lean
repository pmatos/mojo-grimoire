import VersoManual
import MojoGrimoire.Parse.Subscripts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Subscripts` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Subscripts with several indices or a keyword: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.misboundIndices MojoGrimoire.Parse.oneIndex MojoGrimoire.Parse.indexCallees
*Rule: the indices.* The indices of a subscript bind to the parameters of the
getter, and in an assignment to those of the setter but the last, which takes the
assigned value, also where the others are `*xs`. An index of that last parameter's name is an unexpected
keyword.
:::

:::readable MojoGrimoire.Parse.bindIndices MojoGrimoire.Parse.readIndices MojoGrimoire.Parse.readAttribute
*Rule: reading.* A subscript that is read calls the getter with its indices, as
a subscript with one index does. With a setter, it is read as late as that one is.
A pointer names its index `unsafe_offset`. An attribute that a method answers is
read in the same way, with its name as the one index.
:::

:::readable MojoGrimoire.Parse.elementIndex
*Rule: an element at an index of the program's type.* `xs[i]` of a list, an array or a view takes
a value $`i` of a type that conforms to `Indexer` as the `Int` that it stands for.
:::

:::readable MojoGrimoire.Parse.slicePart? MojoGrimoire.Parse.slicesFor MojoGrimoire.Parse.sliceSubscript? MojoGrimoire.Parse.sliceTarget
*Rule: slices among the indices.* A slice is an index as any other: it binds to a parameter of
the getter or the setter, by its position or by its name, and chooses among several of them.
So a struct may have one `__getitem__` for an `Int` and another for a `Slice`.
:::

:::readable MojoGrimoire.Parse.libraryIndex MojoGrimoire.Parse.misfitIndices MojoGrimoire.Parse.isSliceIndex MojoGrimoire.Parse.evaluatedIndices
*Rule: the types of the library.* A list, an array, a String, a number and a
`range` take one index. For the first three, other indices match no method; for a
number or a `range` they are an error of the arguments. None of them takes a slice among
several indices, and an error in a part of such a slice comes first.
:::

:::readable MojoGrimoire.Parse.textSubscript
*Rule: the subscripts of a text.* `t[byte=i]`, `t[codepoint=i]` and `t[grapheme=i]` give a view
of one codepoint or cluster, and with a slice in place of `i` a view of a part of the
text. A step is not allowed. A slice counted in clusters exists only on a view.
:::

:::readable MojoGrimoire.Parse.misfit?
*Rule: the first error.* Of an assignment `s[i] = v`, plain or augmented, the
error reported is that `s` has no getter; else that the getter does not take the
indices; else an error of `v`; and else that the setter does not take them.
:::

:::readable MojoGrimoire.Parse.memberBase
*Rule: a subscript as a place.* `s[i, j].f` is a place, as `s[i].f` is, and so are
`s[i, j][k]` and, where there is a setter, `s[i, j]`: they are read, changed and
stored by the same rules, and `s[i, j]^` is no transfer. This holds when
one getter takes the indices, and one setter takes the same ones, whatever other
declarations the struct has. Either may take any number of indices (`*i`). Where the
struct has several getters and none takes indices of these types, that is
`noMatchingMethod`.
:::

:::readable MojoGrimoire.Parse.storeIndices
*Rule: assignment.* `s[i, j] = v` binds the indices to the getter first, which the
struct must have, and then to the setter, which it calls with the indices and
`v`. Before that, `v` takes the type that the getter gives (see the value of an
assignment to a subscript).
:::

:::readable MojoGrimoire.Parse.augmentIndices
*Rule: augmented assignment.* `s[i, j] += v` binds the indices to the getter and
then to the setter. It evaluates the indices and then `v`, and follows the rules of
`s[i] += v`.
:::

```pins
MojoGrimoire.Parse.isSliceIndex 6521140111082153897

MojoGrimoire.Parse.slicePart? 7910016034908695950

MojoGrimoire.Parse.slicesFor 14186096873725416743

MojoGrimoire.Parse.sliceSubscript? 569447626856523152

MojoGrimoire.Parse.sliceTarget 11053416760531543399

MojoGrimoire.Parse.misboundIndices 11444672455829320467

MojoGrimoire.Parse.oneIndex 10970714050377553163

MojoGrimoire.Parse.indexCallees 10458569549554172605

MojoGrimoire.Parse.bindIndices 1397466073345916254

MojoGrimoire.Parse.readIndices 16921447366289043802

MojoGrimoire.Parse.storeIndices 14826273751963573255

MojoGrimoire.Parse.augmentIndices 1375843111002009834

MojoGrimoire.Parse.readAttribute 1809149760689276699

MojoGrimoire.Parse.libraryIndex 3146582609131042189

MojoGrimoire.Parse.misfitIndices 12314960748473517961

MojoGrimoire.Parse.misfit? 14788257245804677979

MojoGrimoire.Parse.textSubscript 16556946649993309039

MojoGrimoire.Parse.memberBase 371739881138952051

MojoGrimoire.Parse.elementIndex 6282274894065153831

MojoGrimoire.Parse.evaluatedIndices 2747365216188009243
```
