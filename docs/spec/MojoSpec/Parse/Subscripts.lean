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

:::readable MojoGrimoire.Parse.slicesFor MojoGrimoire.Parse.sliceSubscript? MojoGrimoire.Parse.sliceTarget MojoGrimoire.Parse.slicesApart MojoGrimoire.Parse.storedSlices
*Rule: slices among the indices.* A slice is an index as any other: it binds to a parameter of
the getter or the setter, by its position or by its name, and chooses among several of them.
So a struct may have one `__getitem__` for an `Int` and another for a `Slice`. The setter
may take another type of slice than the getter: each of the two gets the one that it takes.
:::

:::readable MojoGrimoire.Parse.libraryIndex MojoGrimoire.Parse.misfitIndices
*Rule: the types of the library.* A list, an array, a String, a number and a
`range` take one index. For the first three, other indices match no method; for a
number or a `range` they are an error of the arguments.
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
the getter and the setter take the same indices, neither takes any number of them
(`*i`), and no index that has an
effect stands before one of an earlier parameter. It holds too when the struct has several
getters or setters: the indices choose the one that is called.
:::

:::readable MojoGrimoire.Parse.storeIndices
*Rule: assignment.* `s[i, j] = v` binds the indices to the getter first, which the
struct must have, and then to the setter, which it calls with the indices and
`v`. Of several setters the one that fits the indices and `v` is called, also when their
last parameters are keyword-only and have different names.
:::

:::readable MojoGrimoire.Parse.augmentIndices
*Rule: augmented assignment.* `s[i, j] += v` binds the indices to the getter and
then to the setter. It evaluates the indices and then `v`, and follows the rules of
`s[i] += v`.
:::

:::readable MojoGrimoire.Parse.manyParts?
*Definition: a choice of getters.* An augmented assignment to `q[…]` has a choice when the
struct of `q` has several getters or several setters, or when neither takes an index. A
getter that returns a reference needs no setter, and what it refers to is changed.
:::

```pins
MojoGrimoire.Parse.manyParts? 4694770002762431056

MojoGrimoire.Parse.slicesFor 16967417096651653492

MojoGrimoire.Parse.sliceSubscript? 3087935406864576027

MojoGrimoire.Parse.sliceTarget 11053416760531543399

MojoGrimoire.Parse.slicesApart 17703992322156792022

MojoGrimoire.Parse.storedSlices 1890227624287608828

MojoGrimoire.Parse.misboundIndices 18067181156709056525

MojoGrimoire.Parse.oneIndex 4188561613009822065

MojoGrimoire.Parse.indexCallees 4217994273550387764

MojoGrimoire.Parse.bindIndices 8242704206838688619

MojoGrimoire.Parse.readIndices 16921447366289043802

MojoGrimoire.Parse.storeIndices 7046945011371607263

MojoGrimoire.Parse.augmentIndices 17059485388396108782

MojoGrimoire.Parse.readAttribute 15849955059389264716

MojoGrimoire.Parse.libraryIndex 8450625834599593216

MojoGrimoire.Parse.misfitIndices 15801900129383743100

MojoGrimoire.Parse.misfit? 14788257245804677979

MojoGrimoire.Parse.textSubscript 5933549942334161582

MojoGrimoire.Parse.memberBase 10711211448688954730

MojoGrimoire.Parse.elementIndex 6282274894065153831
```
