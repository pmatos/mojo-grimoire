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
assigned value. An index of that last parameter's name is an unexpected
keyword.
:::

:::readable MojoGrimoire.Parse.bindIndices MojoGrimoire.Parse.readIndices
*Rule: reading.* A subscript that is read calls the getter with its indices, as
a subscript with one index does. With a setter, it is read as late as that one is.
A pointer names its index `unsafe_offset`.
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
the getter and the setter take the same indices, and when no index that has an
effect stands before one of an earlier parameter.
:::

:::readable MojoGrimoire.Parse.storeIndices
*Rule: assignment.* `s[i, j] = v` binds the indices to the getter first, which the
struct must have, and then to the setter, which it calls with the indices and
`v`.
:::

:::readable MojoGrimoire.Parse.augmentIndices
*Rule: augmented assignment.* `s[i, j] += v` binds the indices to the getter and
then to the setter. It evaluates the indices and then `v`, and follows the rules of
`s[i] += v`.
:::

```pins

MojoGrimoire.Parse.misboundIndices 12701084299405703142

MojoGrimoire.Parse.oneIndex 10970714050377553163

MojoGrimoire.Parse.indexCallees 14100021877966766741

MojoGrimoire.Parse.bindIndices 13296072928017139637


MojoGrimoire.Parse.readIndices 6916326126957310185

MojoGrimoire.Parse.storeIndices 5740416560047154533

MojoGrimoire.Parse.augmentIndices 10870652493168485110

MojoGrimoire.Parse.libraryIndex 4482454889393829620

MojoGrimoire.Parse.misfitIndices 15801900129383743100

MojoGrimoire.Parse.misfit? 14788257245804677979

MojoGrimoire.Parse.textSubscript 4051639145674701341

MojoGrimoire.Parse.memberBase 15281892292284404342
```
