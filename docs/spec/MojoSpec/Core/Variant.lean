import VersoManual
import MojoGrimoire.Core.Variant
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of variants" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.variantField MojoGrimoire.Core.isVariantName
*Definition: a type of variants.* `Variant[A, B]` is a type like that of a
struct, named by its text as a type of tuples is. A variant holds one list
for each of its types, which no program can name. One of them has one
element, the value, and the others are empty. The values of a `union` are held
in the same way. Moving a variant moves the
value itself, as moving an optional value does.
:::

:::readable MojoGrimoire.Core.variantMethods MojoGrimoire.Core.variantParameters MojoGrimoire.Core.variantMethod MojoGrimoire.Core.isVariantMethod
*Definition: the methods for one type.* A method that takes a type in
brackets, such as `v.isa[A]()`, stands for one method for each type that the
variant lists, and `replace` for one for each pair of them. `set` takes the
type of its argument. `unwrap` and `unsafe_unwrap` are one method here, and
so are `replace` and `unsafe_replace`: the two differ only where the variant
holds a value of another type, which the unsafe ones leave undefined.
The parameter in brackets is named `T`, and those of `replace` are `Tin` and `Tout`.
:::

:::readable MojoGrimoire.Core.methodName?
*Definition: a method that is named and not called.* `p.m` names the method `m` of `p`, and
`v.isa[Int]` one of a variant with its type.
:::

:::readable MojoGrimoire.Core.newNone
*Definition: a value of `NoneType`.* `NoneType()` gives one. `None` is a literal,
which a variant does not take for a value of its type `NoneType`.
:::

:::readable MojoGrimoire.Core.typeMissing
*Definition: what a variant lacks.* A use of a variant for a type that it
does not list is a call of a function that fails when it is instantiated.
:::

```pins

MojoGrimoire.Core.variantField 11987498694131061655

MojoGrimoire.Core.isVariantName 5774412850560009627

MojoGrimoire.Core.variantMethods 17034635516893737598

MojoGrimoire.Core.variantMethod 13007744307513055479

MojoGrimoire.Core.isVariantMethod 13106547407659676826

MojoGrimoire.Core.typeMissing 11440674385250300376

MojoGrimoire.Core.newNone 3997706197314550521

MojoGrimoire.Core.variantParameters 3079927911930802465

MojoGrimoire.Core.methodName? 14704154719760757160
```
