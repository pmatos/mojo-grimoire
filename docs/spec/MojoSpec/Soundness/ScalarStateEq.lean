import VersoManual
import MojoGrimoire.Soundness.ScalarStateEq
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Equality of scalar loop-head states" =>

:::moduleDocs (fingerprint := "6158208493268650153")
:::

Equality at a scalar loop head identifies the outer bindings available to the next iteration.

:::readable MojoGrimoire.Soundness.eqScalarVarOfBeq (fingerprint := "3713077883074809130")
When a variable compares equal to an owned Int or Bool variable, every field agrees, including the lists of moved, initialized and held parts.
:::

:::readable MojoGrimoire.Soundness.eqScalarVarsOfBeq (fingerprint := "11882330555186181896")
When the incoming frame consists of ordinary owned scalars, equality at the loop head implies equality of the complete lists of local variables.
:::
