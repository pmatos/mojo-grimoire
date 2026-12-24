import VersoManual
import MojoGrimoire.Parse.BareTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types written without parameters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bareName MojoGrimoire.Parse.isBareType MojoGrimoire.Parse.standsFor MojoGrimoire.Parse.bareDecl
*Rule: a declaration with a bare type.* `var xs: List = e` is `var xs: T = e`
with the type $`T` that $`e` has alone. `List`, `Array`, `SIMD` and `Scalar` can
stand so, also as `List[_]` and `List[...]`. A list literal
gives a `List` of the type that its first element has, and the others convert to
that type. An empty literal gives no type, which is
$`\mathsf{noMatchingInit}`, and a value of another kind is a
$`\mathsf{typeMismatch}`.
:::

:::readable MojoGrimoire.Parse.typedRef MojoGrimoire.Parse.standsAlone MojoGrimoire.Parse.misfitRef
*Rule: a `ref` with a type.* In `ref x: T = e` the type $`T` must be the type
of $`e`, or its name without parameters. Nothing converts, for a conversion
would make a new value.
:::

```pins

MojoGrimoire.Parse.standsFor 18351611999845288283

MojoGrimoire.Parse.bareDecl 6154012662432344365

MojoGrimoire.Parse.typedRef 15316676408260274471

MojoGrimoire.Parse.standsAlone 1444234772735330995

MojoGrimoire.Parse.misfitRef 11529294950061272340

MojoGrimoire.Parse.bareName 4277109153681452786

MojoGrimoire.Parse.isBareType 3124056862920728007
```
