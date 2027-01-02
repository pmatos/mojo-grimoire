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

:::readable MojoGrimoire.Comptime.thinText MojoGrimoire.Comptime.traitType?
*Definition: the type that such a trait describes.* A function type without `thin` is the name of a trait. What a
call of its values takes and gives is the type with the same text and `thin`.
:::

```pins
MojoGrimoire.Comptime.boundedType 2809758917246950584

MojoGrimoire.Comptime.thinText 6169799324351638182

MojoGrimoire.Comptime.traitType? 12380122120844126753
```
