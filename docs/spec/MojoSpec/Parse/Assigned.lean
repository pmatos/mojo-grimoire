import VersoManual
import MojoGrimoire.Parse.Assigned
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions that assign" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.onceAssigned
*Definition: an expression after its assignments.* The type of an expression
with `x := e` in it is its type with $`x` in place of the assignment.
:::

:::readable MojoGrimoire.Parse.namesPlainly MojoGrimoire.Parse.namesPlainly.plain MojoGrimoire.Parse.TyEnv.pickedAfter
*Rule: a conditional whose arms assign.* `x if c else (y := e)` is a reference
to $`x` or to $`y`, as `x if c else y` is, when their type is kept in memory.
For a type passed by value the conditional is a new value.
:::

```pins

MojoGrimoire.Parse.onceAssigned 17674281132937027403

MojoGrimoire.Parse.namesPlainly 6893832742013649675

MojoGrimoire.Parse.namesPlainly.plain 9717844509291816332

MojoGrimoire.Parse.TyEnv.pickedAfter 6405345899129962978
```
