import VersoManual
import MojoGrimoire.Soundness.ScalarStateEq
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Equality of scalar loop-head states" =>

:::moduleDocs (fingerprint := "18402468013848854723")
:::

Equality at a scalar loop head identifies the outer bindings available to the next iteration.

:::readable MojoGrimoire.Soundness.eqScalarVarOfBeq (fingerprint := "979575083895854062")
When a variable compares equal to a variable owned, `read` or `mut`, every field agrees, including the lists of moved, initialized and held parts.
:::

:::readable MojoGrimoire.Soundness.eqScalarVarsOfBeq (fingerprint := "13966794639538363510")
When the incoming frame is the scope of a function, of ordinary variables, each owned, `read` or `mut`, equality at the loop head implies equality of the complete lists of local variables.
:::
