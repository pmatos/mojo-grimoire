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
of optional values, those of vectors, those of hashers and `Slice` are declared
by the programs that use them.
:::

:::readable MojoGrimoire.Core.heldField MojoGrimoire.Core.heldPlace MojoGrimoire.Core.referent MojoGrimoire.Core.heldBy
*Definition: what an optional value holds.* An `Optional[T]` holds a list of at most
one value of the type $`T`, which no program can name. What it holds is a
place, the element of that list, and the reference that a method of the
optional value returns points there. An optional value can be copied when
what it holds can. The lanes of a vector are held in the same way.
:::

:::readable MojoGrimoire.Core.isCall MojoGrimoire.Core.isNotCall
*Definition: `is` and `is not`.* Before the types of the operands are known,
`a is b` and `a is not b` are calls of functions with these names.
:::

```pins

MojoGrimoire.Core.optionalName 3459318581656897381

MojoGrimoire.Core.isOptionalName 3884483681301797035

MojoGrimoire.Core.isOptionalTy 14975550652467378426

MojoGrimoire.Core.isAppliedName 3575207311228823197

MojoGrimoire.Core.isAppliedTy 9627911123444486924

MojoGrimoire.Core.heldField 14909515703696362797

MojoGrimoire.Core.heldPlace 14401070319114455739

MojoGrimoire.Core.referent 12596284981271477769

MojoGrimoire.Core.heldBy 2699422396888511088

MojoGrimoire.Core.isCall 11477376840384258542

MojoGrimoire.Core.isNotCall 10704633655720050238
```
