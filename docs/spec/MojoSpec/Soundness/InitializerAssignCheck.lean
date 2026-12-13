import VersoManual
import MojoGrimoire.Soundness.InitializerAssignCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type and effect of a receiver field assignment" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.checkedInitializerAssign
Follow the declared fields from `self` to the destination of an assignment. Suppose every locally bound reference has only whole variables as origins. The expression on the right has the same validation as an ordinary value, needs neither contextual list typing nor a length diagnostic for a list literal where `Int` is expected, and can affect only the recorded changes during validation.

If the assignment is accepted, the property established for the expression's type holds at the destination type. The receiver keeps its name, type and access. Its lifetime marks are exactly those left by initializing the destination path. Every other binding is unchanged.
:::

:::readable MojoGrimoire.Soundness.checkedDirectField
The same field rule applies to other direct variables, including mutable parameters. Successful validation establishes permission to write through the starting variable. The declared field path gives the type required of the value assigned.
:::

```pins
MojoGrimoire.Soundness.checkedInitializerAssign 9478294063552984952

MojoGrimoire.Soundness.checkedDirectField 15840947243595904029
```
