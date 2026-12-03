import VersoManual
import MojoGrimoire.Soundness.ScalarLoopCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar loop backedges" =>

:::moduleDocs (fingerprint := "15887178655088548106")
:::

:::readable MojoGrimoire.Soundness.ScalarLoopCheck.visit MojoGrimoire.Soundness.ScalarLoopCheck.fullOfNoFresh MojoGrimoire.Soundness.ScalarLoopCheck.visit_ok (fingerprint := "6526915201092745432")
The checker visits pairs of locals from before and after the body. If the check succeeds, no previously initialized root has acquired a new uninitialized part. This visit preserves the checker state.
:::

:::readable MojoGrimoire.Soundness.checkedLoopFull (fingerprint := "10347684425950275653")
For a live body in the flow phase, the executable loop check guarantees that every incoming root known to be initialized is still initialized at the end of the body.
:::
