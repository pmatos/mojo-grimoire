import VersoManual
import MojoGrimoire.Soundness.ScalarStateEq
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Equality of scalar loop-head states" =>

:::moduleDocs
:::

Equality at a loop head identifies the outer bindings available to the next iteration.

:::readable MojoGrimoire.Soundness.accessEqOfBeq
Two ways of holding a variable that compare equal are the same, a reference's origins included.
:::

:::readable MojoGrimoire.Soundness.eqVarOfBeq
When two variables compare equal, every field agrees, including the way each is held and the lists of moved, initialized and held parts.
:::

:::readable MojoGrimoire.Soundness.eqVarsOfBeq
Equality at the loop head implies equality of the complete lists of local variables, references included.
:::

```pins
MojoGrimoire.Soundness.accessEqOfBeq 11214140746303213389

MojoGrimoire.Soundness.eqVarOfBeq 9456935879136961151

MojoGrimoire.Soundness.eqVarsOfBeq 45674158858375528
```
