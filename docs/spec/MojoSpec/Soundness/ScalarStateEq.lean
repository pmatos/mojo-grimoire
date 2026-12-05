import VersoManual
import MojoGrimoire.Soundness.ScalarStateEq
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Equality of scalar loop-head states" =>

:::moduleDocs (fingerprint := "796552179630733088")
:::

Equality at a scalar loop head identifies the outer bindings available to the next iteration.

:::readable MojoGrimoire.Soundness.eqScalarVarOfBeq (fingerprint := "5371900569696614991")
When a variable compares equal to an Int or Bool variable, owned, `read` or `mut`, every field agrees, including the lists of moved, initialized and held parts.
:::

:::readable MojoGrimoire.Soundness.eqScalarVarsOfBeq (fingerprint := "11882330555186181896")
When the incoming frame is a scalar scope, of ordinary scalars, each owned, `read` or `mut`, equality at the loop head implies equality of the complete lists of local variables.
:::
