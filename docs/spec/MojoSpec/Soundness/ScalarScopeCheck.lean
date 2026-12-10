import VersoManual
import MojoGrimoire.Soundness.ScalarScopeCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar scope exits" =>

:::moduleDocs
:::

A scalar scope exit removes exactly the declarations belonging to that scope.

:::readable MojoGrimoire.Soundness.endReads
Checking whether a local may end can reject. A successful check changes nothing but the changes it records.
:::

:::readable MojoGrimoire.Soundness.checkedScopeExit
Leaving a scope removes the prefix of variables introduced since entry. It preserves the order of outer variables, reachability, the current phase of validation and whether every check runs everywhere.
:::

```pins
MojoGrimoire.Soundness.endReads 16174000604383528854

MojoGrimoire.Soundness.checkedScopeExit 5322726849876860967
```
