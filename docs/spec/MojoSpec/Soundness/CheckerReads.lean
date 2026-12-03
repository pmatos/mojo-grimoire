import VersoManual
import MojoGrimoire.Soundness.CheckerReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading a checker frame" =>

:::moduleDocs (fingerprint := "10157636900877498337")
:::

:::readable MojoGrimoire.Soundness.CheckReads (fingerprint := "3950304228471376288")
A check reads the frame when each successful run returns the original state and its value satisfies the stated condition. The condition places no obligation on a run that returns an error.
:::

:::readable MojoGrimoire.Soundness.CheckReads.pure MojoGrimoire.Soundness.CheckReads.get MojoGrimoire.Soundness.CheckReads.lift MojoGrimoire.Soundness.CheckReads.fail (fingerprint := "13632852150592350576")
Returning a value, inspecting the current state and lifting an ordinary result preserve the frame. A thrown error has no successful result.
:::

:::readable MojoGrimoire.Soundness.CheckReads.bind MojoGrimoire.Soundness.CheckReads.weaken MojoGrimoire.Soundness.CheckReads.catchAll (fingerprint := "10931203505291216877")
Sequential checks may pass a result and its established condition to the continuation. A weaker condition follows by implication. Recovery from an error must establish the same condition from the original frame.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectAfter MojoGrimoire.Soundness.CheckReads.rejectMisfit MojoGrimoire.Soundness.CheckReads.typedFirst (fingerprint := "8998339261536848180")
When a diagnostic is already known, checking an operand first can select which error to report. Only a successful primary check can return from this diagnostic ordering.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectFolded (fingerprint := "12599045911006142768")
A folded-test diagnostic either rejects the expression or returns with the frame unchanged.
:::
