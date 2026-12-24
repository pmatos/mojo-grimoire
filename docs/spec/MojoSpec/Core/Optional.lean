import VersoManual
import MojoGrimoire.Core.Optional
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of optional values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.optionalName MojoGrimoire.Core.isOptionalName MojoGrimoire.Core.isOptionalTy MojoGrimoire.Core.isAppliedName MojoGrimoire.Core.isAppliedTy
*Definition: a type of optional values.* `Optional[T]` is a type like that of
a struct, and its name is its text, as for a type of tuples. Two such types
are equal when they hold values of the same type. The types of tuples, those
of optional values, of vectors, of dictionaries, of their pairs and of sets, those of
hashers, `Slice`, `StaticString` and `Codepoint` are declared by the programs that use them.
:::

:::readable MojoGrimoire.Core.heldField MojoGrimoire.Core.heldPlace MojoGrimoire.Core.referent MojoGrimoire.Core.insideHidden MojoGrimoire.Core.heldBy MojoGrimoire.Core.heldInside
*Definition: what an optional value holds.* An `Optional[T]` holds a list of at most
one value of the type $`T`, which no program can name. What it holds is a
place, the element of that list, and the reference that a method of the
optional value returns points there. For a dictionary the reference points
to the value of one of its pairs. Such a place lies in a part of the struct
that its user cannot name (`insideHidden`). An optional value can be copied when
what it holds can. It holds the value itself, as an array of one element does
(`heldInside`), so a move of the optional value moves what it holds. The lanes of
a vector are held in the same way, and so are the value of a variant and the values
of the cases of a `union`.
:::

:::readable MojoGrimoire.Core.isCall MojoGrimoire.Core.isNotCall
*Definition: `is` and `is not`.* Before the types of the operands are known,
`a is b` and `a is not b` are calls of functions with these names.
:::

```pins

MojoGrimoire.Core.optionalName 16316088690998782927

MojoGrimoire.Core.isOptionalName 10186315839834912995

MojoGrimoire.Core.isOptionalTy 18016315633174142542

MojoGrimoire.Core.isAppliedName 4711163637446205043

MojoGrimoire.Core.isAppliedTy 16840149429593206823

MojoGrimoire.Core.heldField 17964420330779208588

MojoGrimoire.Core.heldPlace 16422632311819507757

MojoGrimoire.Core.referent 3874522161965010299

MojoGrimoire.Core.heldBy 229326461103735015

MojoGrimoire.Core.isCall 4082286309660937074

MojoGrimoire.Core.isNotCall 2684563533547806482

MojoGrimoire.Core.insideHidden 7010653660418664095

MojoGrimoire.Core.heldInside 3310943329802650361
```
