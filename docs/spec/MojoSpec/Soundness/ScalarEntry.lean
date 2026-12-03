import VersoManual
import MojoGrimoire.Soundness.ScalarEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar source programs" =>

:::moduleDocs (fingerprint := "6006572401211058900")
:::

:::readable MojoGrimoire.Soundness.declared_scalar_source MojoGrimoire.Soundness.declaredBlock_scalar_source (fingerprint := "15200753085426990092")
An integer or Boolean declaration with a source name needs no destructor-owned slot. This holds throughout nested branches and loops.
:::

:::readable MojoGrimoire.Soundness.elabProgram_scalar_source (fingerprint := "5953709330043669287")
Applying elaboration to a source program in the scalar main fragment gives back the identical program. The result holds independently of checker acceptance and the recorded declaration order.
:::
