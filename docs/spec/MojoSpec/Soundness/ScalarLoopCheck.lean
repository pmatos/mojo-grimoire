import VersoManual
import MojoGrimoire.Soundness.ScalarLoopCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar loop backedges" =>

:::moduleDocs (fingerprint := "2277146463409332316")
:::

At a reachable loop backedge, a variable definitely initialized on entry must still be initialized after the iteration.

:::readable MojoGrimoire.Soundness.ScalarLoopCheck.visit MojoGrimoire.Soundness.ScalarLoopCheck.fullOfNoFresh MojoGrimoire.Soundness.ScalarLoopCheck.visit_ok (fingerprint := "6526915201092745432")
Compare each variable before the body with its binding after the body. The backedge is valid only if an initialized root gains no new uninitialized part. This comparison preserves the validation state.
:::

:::readable MojoGrimoire.Soundness.checkedLoopFull (fingerprint := "9738470012999896523")
For a reachable body that passes flow validation, every incoming root known to be initialized is still initialized at the end of the body.
:::
