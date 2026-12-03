import VersoManual
import MojoGrimoire.Soundness.ScalarStateEq
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Comparing the checker states at a loop head" =>

:::moduleDocs (fingerprint := "6158208493268650153")
:::

:::readable MojoGrimoire.Soundness.eqScalarVarOfBeq (fingerprint := "3713077883074809130")
When a variable compares equal to an owned Int or Bool variable, every field agrees, including the lists of moved, initialized and held parts.
:::

:::readable MojoGrimoire.Soundness.eqScalarVarsOfBeq (fingerprint := "11882330555186181896")
The executable state comparison used at a loop head implies equality of the complete lists of local variables when the incoming frame consists of ordinary owned scalars.
:::
