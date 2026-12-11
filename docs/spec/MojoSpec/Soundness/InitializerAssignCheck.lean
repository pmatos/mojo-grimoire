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

If the assignment is accepted, the property established for the expression's type holds at the destination type. The receiver keeps its name, type and access. Its uninitialized parts are those left by initializing the destination path. Every other binding is unchanged.
:::

```pins
MojoGrimoire.Soundness.checkedInitializerAssign 8132238565394323051
```
