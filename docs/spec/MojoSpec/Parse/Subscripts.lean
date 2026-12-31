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

:::readable MojoGrimoire.Parse.misboundIndices MojoGrimoire.Parse.oneIndex
*Rule: the indices.* The indices of a subscript bind to the parameters of the
getter, and in an assignment to those of the setter but the last, which takes the
assigned value, also where the others are `*xs`. An index of that last parameter's name is an unexpected
keyword.
:::

:::readable MojoGrimoire.Parse.bindIndices MojoGrimoire.Parse.readIndices MojoGrimoire.Parse.readAttribute
*Rule: reading.* A subscript that is read calls the getter with its indices, as
a subscript with one index does. With a setter, it is read as late as that one is.
A pointer names its index `unsafe_offset`. A subscript of a text for C is wrong
whatever its index is, since such a text has no elements. An attribute that a method answers is
read in the same way, with its name as the one index. A tuple has one index, a
number, and a variant one, a type: a second index is `arityMismatch`, and an index of
a tuple by keyword is `unexpectedKeyword`.
:::

:::readable MojoGrimoire.Parse.elementIndex
*Rule: an element at an index of the program's type.* `xs[i]` of a list, an array or a view takes
a value $`i` of a type that conforms to `Indexer` as the `Int` that it stands for.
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
A method named without a call, `t[byte=v.m]`, is no index (`noMatchingMethod`).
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
`noMatchingMethod`. Where several getters or setters take as many indices, the types of the
indices choose the one that is called.
:::

:::readable MojoGrimoire.Parse.storeIndices
*Rule: assignment.* `s[i, j] = v` binds the indices to the getter first, which the
struct must have, and then to the setter, which it calls with the indices and
`v`. Of several setters the one that fits the indices and `v` is called, also when their
last parameters are keyword-only and have different names.
Before that, `v` takes the type that the getter gives (see the value of an
assignment to a subscript).
:::

:::readable MojoGrimoire.Parse.augmentIndices
*Rule: augmented assignment.* `s[i, j] += v` binds the indices to the getter and
then to the setter. It evaluates the indices and then `v`, and follows the rules of
`s[i] += v`.
:::

:::readable MojoGrimoire.Parse.unstored
*Rule: no setter.* When the getter gives a value and no reference, and the struct has no setter, nothing stores
what is assigned to `s[i, j]`: `s[i, j] = v` and `s[i, j] += v` are `immutablePlace`. An error in the call of
the getter comes first, and one in `v` does not count.
:::

:::readable MojoGrimoire.Parse.manyParts?
*Definition: a choice of getters.* An augmented assignment to `q[…]` has a choice when the
struct of `q` has several getters or several setters, or when neither takes an index. A
getter that returns a reference needs no setter, and what it refers to is changed.
:::

:::readable MojoGrimoire.Parse.severalSetters
*Rule: several setters.* When a struct has several `__setitem__`, the indices and the value choose one, after the
value has the type that the getter gives.
:::

```pins
MojoGrimoire.Parse.manyParts? 17311293509241706200

MojoGrimoire.Parse.isSliceIndex 6521140111082153897

MojoGrimoire.Parse.misboundIndices 11444672455829320467

MojoGrimoire.Parse.oneIndex 4188561613009822065

MojoGrimoire.Parse.bindIndices 7122303135433609664

MojoGrimoire.Parse.readIndices 16921447366289043802

MojoGrimoire.Parse.storeIndices 15705494193834150337

MojoGrimoire.Parse.augmentIndices 4587422137654519684

MojoGrimoire.Parse.readAttribute 15849955059389264716

MojoGrimoire.Parse.libraryIndex 3146582609131042189

MojoGrimoire.Parse.misfitIndices 12314960748473517961

MojoGrimoire.Parse.misfit? 14788257245804677979

MojoGrimoire.Parse.textSubscript 11133524196604127647

MojoGrimoire.Parse.memberBase 10467297184971109828

MojoGrimoire.Parse.elementIndex 6282274894065153831

MojoGrimoire.Parse.evaluatedIndices 2747365216188009243

MojoGrimoire.Parse.severalSetters 15453191077768326745

MojoGrimoire.Parse.unstored 1020602649206628933
```
