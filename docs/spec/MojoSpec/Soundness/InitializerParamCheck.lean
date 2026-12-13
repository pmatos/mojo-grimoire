import VersoManual
import MojoGrimoire.Soundness.InitializerParamCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The receiver after a parameter assignment" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.checkedInitializerParam
Consider an initializer with a `mut` parameter. Suppose the right-hand side of an assignment to that parameter validates as an ordinary value, can affect only the recorded changes and needs neither contextual list typing nor a length diagnostic for a list literal where `Int` is expected.

Suppose also that the destination type admits no function conversion. If the assignment is accepted, the property established for the expression holds at the parameter's declared type. The parameter is still fully initialized and the receiver has exactly the same fields left to initialize. For example, assigning `x = 0` between writes to `self.left` and `self.right` preserves the first write and leaves the second field pending.
:::

:::readable MojoGrimoire.Soundness.checkedParamAssignment
A mutable parameter with its original entry record obeys the same rule in an ordinary function when its type admits no function conversion. Only the recorded changes can differ after the assignment.
:::

```pins
MojoGrimoire.Soundness.checkedInitializerParam 14468755356277797543

MojoGrimoire.Soundness.checkedParamAssignment 2720534501109888470
```
