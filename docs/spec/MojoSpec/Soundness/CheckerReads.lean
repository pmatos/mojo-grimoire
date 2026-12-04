import VersoManual
import MojoGrimoire.Soundness.CheckerReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation that preserves local bindings" =>

:::moduleDocs (fingerprint := "10157636900877498337")
:::

Validating a scalar operand establishes its type and whether its variables may be read. Later operands can use the same local bindings and ownership information.

:::readable MojoGrimoire.Soundness.CheckReads (fingerprint := "3950304228471376288")
A validation rule preserves its starting state when every successful application returns that state and a result with the required property. A rejected expression supplies no result.
:::

:::readable MojoGrimoire.Soundness.CheckReads.pure MojoGrimoire.Soundness.CheckReads.get MojoGrimoire.Soundness.CheckReads.lift MojoGrimoire.Soundness.CheckReads.fail (fingerprint := "13632852150592350576")
Using a known result or looking up the current state preserves all facts about local variables. An error prevents the rule from producing a result.
:::

:::readable MojoGrimoire.Soundness.CheckReads.bind MojoGrimoire.Soundness.CheckReads.weaken MojoGrimoire.Soundness.CheckReads.catchAll (fingerprint := "10931203505291216877")
For a sequence of such rules, each result is available to the next rule in the same state. Any consequence of the result also holds. If a rule recovers from an error, the recovery starts in the original state and must meet the same requirements.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectAfter MojoGrimoire.Soundness.CheckReads.rejectMisfit MojoGrimoire.Soundness.CheckReads.typedFirst (fingerprint := "8998339261536848180")
If an operator already has a type mismatch, an error in an operand can take precedence. Choosing the first error still rejects the expression.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectFolded (fingerprint := "12599045911006142768")
A test subject to the constant-folding restriction is rejected when that restriction applies. Otherwise validation continues with the same local bindings.
:::
