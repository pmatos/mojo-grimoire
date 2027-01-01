import VersoManual
import MojoGrimoire.Comptime.BoundedType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Type parameters as types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.boundedType
*Definition: archetypes.* A type parameter `T: K & L` stands as a type of
which only the bounds are known: it has the members that `K` and `L` promise. A
value of it is copied, moved or destroyed only when a bound says so. It is made
as the initializers say that `K` and `L` ask for, and with no argument when a
bound is `Defaultable`. Where `K` and `L` ask for methods of one name with other
types of parameters, it has them all.
:::

```pins
MojoGrimoire.Comptime.boundedType 14125065862314160906
```
