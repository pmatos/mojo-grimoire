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

:::readable MojoGrimoire.Comptime.boundsOf
*Definition: bounds of a type parameter.* They are the traits after its `:`. A bound may be a
constant that names several traits.
:::

```pins
MojoGrimoire.Comptime.typeOrTraits? 12493373624501968371

MojoGrimoire.Comptime.boundsOf 4054138674746791987
```
