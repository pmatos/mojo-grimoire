import VersoManual
import MojoGrimoire.Comptime.BodyNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names of bodies: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.takenDefault? MojoGrimoire.Comptime.bodyName MojoGrimoire.Comptime.State.sight
A body and its copies have one name. That of a method is made of the struct as the program declares it, of the
method and of the types of its parameters. A default method that a struct takes from a trait has
the name of the trait's method. A function inside another has the name that its number gives, with `__init__` or `__call__` for a closure. All copies see the same extensions.
:::

```pins
MojoGrimoire.Comptime.takenDefault? 11832876193959960112

MojoGrimoire.Comptime.bodyName 15264138454505334508

MojoGrimoire.Comptime.State.sight 16855385280446174951
```
