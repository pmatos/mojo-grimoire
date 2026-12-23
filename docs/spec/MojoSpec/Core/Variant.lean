import VersoManual
import MojoGrimoire.Core.Variant
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of variants" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.heldMark MojoGrimoire.Core.variantField MojoGrimoire.Core.isVariantName
*Definition: a type of variants.* `Variant[A, B]` is a type like that of a
struct, named by its text as a type of tuples is. A variant holds one list
for each of its types, which no program can name. One of them has one
element, the value, and the others are empty. Moving a variant moves the
value itself, as moving an optional value does.
:::

:::readable MojoGrimoire.Core.variantMethods MojoGrimoire.Core.variantMethod MojoGrimoire.Core.isVariantMethod
*Definition: the methods for one type.* A method that takes a type in
brackets, such as `v.isa[A]()`, stands for one method for each type that the
variant lists, and `replace` for one for each pair of them. `set` takes the
type of its argument. `unwrap` and `unsafe_unwrap` are one method here, and
so are `replace` and `unsafe_replace`: the two differ only where the variant
holds a value of another type, which the unsafe ones leave undefined.
:::

:::readable MojoGrimoire.Core.newNone
*Definition: a value of `NoneType`.* `NoneType()` gives one. `None` is a literal,
which a variant does not take for a value of its type `NoneType`.
:::

:::readable MojoGrimoire.Core.typeMissing MojoGrimoire.Core.unmodelledVariantMembers
*Definition: what a variant lacks.* A use of a variant for a type that it
does not list is a call of a function that fails when it is instantiated.
`deinit_with` and `is_type_supported` are outside the language described here.
:::

```pins

MojoGrimoire.Core.heldMark 7539466099892768513

MojoGrimoire.Core.variantField 5476316189002615277

MojoGrimoire.Core.isVariantName 5774412850560009627

MojoGrimoire.Core.variantMethods 5116886101647421541

MojoGrimoire.Core.variantMethod 13007744307513055479

MojoGrimoire.Core.isVariantMethod 13106547407659676826

MojoGrimoire.Core.typeMissing 11440674385250300376

MojoGrimoire.Core.unmodelledVariantMembers 10468759246449018252

MojoGrimoire.Core.newNone 3997706197314550521
```
