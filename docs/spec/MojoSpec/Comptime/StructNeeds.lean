import VersoManual
import MojoGrimoire.Comptime.StructNeeds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A struct in its own parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.structsOf MojoGrimoire.Comptime.neededStructs MojoGrimoire.Comptime.selfNeeding?
*Rule: a struct in its own parameters.* The type and the traits of a parameter in brackets
have to be known before the struct is. So `struct S[n: List[S]]`, or two structs whose
parameters name each other, are `recursiveStruct`. The parameters of a function type and the texts in it are no such names:
`def scale[F: def(scale: Int) -> Int](f: F)` is fine.
:::

```pins
MojoGrimoire.Comptime.structsOf 9300097744235389166

MojoGrimoire.Comptime.neededStructs 18140255692799183329

MojoGrimoire.Comptime.selfNeeding? 3400713520979763496
```
