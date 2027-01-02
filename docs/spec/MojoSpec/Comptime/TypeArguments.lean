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

:::readable MojoGrimoire.Comptime.appliedBound? MojoGrimoire.Comptime.boundsOf
*Definition: bounds of a type parameter.* They are the traits after its `:`. A bound may be a
constant that names several traits, and one with parameters in brackets, `F: L[Int]`.
:::

:::readable MojoGrimoire.Comptime.paramTy
*Definition: what a parameter takes.* A parameter in brackets with traits after its `:` takes a type, and any other takes
a value of the type that stands there. A function type is a trait there when it is not `thin`, and otherwise the type of a value.
A constant may name either.
:::

```pins
MojoGrimoire.Comptime.typeOrTraits? 5088641921437410320

MojoGrimoire.Comptime.boundsOf 3891913342063972135

MojoGrimoire.Comptime.paramTy 2590198486567927966

MojoGrimoire.Comptime.appliedBound? 15784539341026686383
```
