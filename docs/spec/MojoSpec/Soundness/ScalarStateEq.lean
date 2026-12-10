import VersoManual
import MojoGrimoire.Soundness.ScalarStateEq
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Equality of scalar loop-head states" =>

:::moduleDocs (fingerprint := "5403426426829748314")
:::

Equality at a loop head identifies the outer bindings available to the next iteration.

:::readable MojoGrimoire.Soundness.accessEqOfBeq (fingerprint := "11214140746303213389")
Two ways of holding a variable that compare equal are the same, a reference's origins included.
:::

:::readable MojoGrimoire.Soundness.eqVarOfBeq (fingerprint := "9456935879136961151")
When two variables compare equal, every field agrees, including the way each is held and the lists of moved, initialized and held parts.
:::

:::readable MojoGrimoire.Soundness.eqVarsOfBeq (fingerprint := "45674158858375528")
Equality at the loop head implies equality of the complete lists of local variables, references included.
:::
