import VersoManual
import MojoGrimoire.Comptime.TypeArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types as arguments: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.typeOrTraits?
*Definition: types as arguments.* An argument in brackets is a type, a
vector type among them, or some traits when it is written as one, or when it
names a constant or a parameter that is one. The type `IntLiteral` leaves a parameter
open, so its name alone is `invalidType`, as those of the other types of literals are.
:::

:::readable MojoGrimoire.Comptime.structsOf MojoGrimoire.Comptime.neededStructs MojoGrimoire.Comptime.selfNeeding?
*Rule: a struct in its own parameters.* The type and the traits of a parameter in brackets
have to be known before the struct is. So `struct S[n: List[S]]`, or two structs whose
parameters name each other, are `recursiveStruct`.
:::

```pins
MojoGrimoire.Comptime.typeOrTraits? 12493373624501968371

MojoGrimoire.Comptime.structsOf 8251957908710366852

MojoGrimoire.Comptime.neededStructs 18140255692799183329

MojoGrimoire.Comptime.selfNeeding? 3400713520979763496
```
