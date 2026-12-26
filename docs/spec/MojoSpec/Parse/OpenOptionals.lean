import VersoManual
import MojoGrimoire.Parse.OpenOptionals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over an optional value of a type parameter: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.openHeld? MojoGrimoire.Parse.TyEnv.openLoop
*Rule: the name refers to the value.* With `d: Optional[T]` of a type parameter `T`, the name of
`for x in d` refers to the value in `d`, if there is one. So the loop needs neither that a `T` can be
copied nor that it can be destroyed:
```
def shows[T: AnyType](d: Optional[T]):
    for x in d:
        print("one")
```
`for var x in d^` gives the value up, so `T` must be `Movable & Deinitable`. Otherwise the loop is
`unprovenConstraint`.
:::

```pins

MojoGrimoire.Parse.openHeld? 11862180047316092572

MojoGrimoire.Parse.TyEnv.openLoop 17672987950148335041
```
