import VersoManual
import MojoGrimoire.Soundness.InitializerRecurCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments of a recursive construction" =>

:::moduleDocs
:::

In an initializer for `Pair`, the expression `Pair(self.first + 1, n)` reads the current receiver’s `first` field. The new receiver has its own storage.

:::readable MojoGrimoire.Soundness.checkedInitializerRecur
Suppose the parameters after `out self` are scalars or borrowed structs with non-temporary names and functions belong to the shared fragment. A recursive construction can use scalar expressions including calls and initialized fields of the current receiver. It can forward a borrowed parameter or one of its struct fields to a read-only struct parameter. Each mutable argument must be a variable that may change, and mutable arguments must reach distinct roots. Successful validation supplies one argument per ordinary parameter and establishes that each argument runs at its parameter’s type.
:::

```pins
MojoGrimoire.Soundness.checkedInitializerRecur 15483666673325577005
```
