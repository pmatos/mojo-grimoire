import VersoManual
import MojoGrimoire.Soundness.CheckerReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation that preserves local bindings" =>

:::moduleDocs (fingerprint := "18274701829079568382")
:::

Validating a scalar operand establishes its type and whether its variables may be read. Later operands can use the same local bindings and ownership information. A call may record the places it changes, which later operands of the same statement are validated against, and nothing else; whatever changes were recorded before, it behaves the same. A step that changes the state is described instead by what holds of its result and the state it leaves on every successful run.

:::readable MojoGrimoire.Soundness.CheckReads (fingerprint := "9485695966041962256")
A validation rule preserves its starting state when every successful application, from that state with any changes recorded, returns that state, with some changes recorded, and a result with the required property. A rejected expression supplies no result.
:::

:::readable MojoGrimoire.Soundness.CheckReads.pure MojoGrimoire.Soundness.CheckReads.get MojoGrimoire.Soundness.CheckReads.bindGet MojoGrimoire.Soundness.CheckReads.lift MojoGrimoire.Soundness.CheckReads.fail (fingerprint := "10979125982633159356")
Using a known result or looking up the current state preserves all facts about local variables; the state looked up is the starting one, with the changes recorded so far, so a rule that looks it up preserves the state when what follows does, whatever the changes. An error prevents the rule from producing a result.
:::

:::readable MojoGrimoire.Soundness.CheckReads.bind MojoGrimoire.Soundness.CheckReads.weaken MojoGrimoire.Soundness.CheckReads.catchAll (fingerprint := "10931203505291216877")
For a sequence of such rules, each result is available to the next rule in the same state, with the changes it recorded. Any consequence of the result also holds. If a rule recovers from an error, the recovery starts in the original state and must meet the same requirements.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectAfter MojoGrimoire.Soundness.CheckReads.rejectMisfit MojoGrimoire.Soundness.CheckReads.typedFirst (fingerprint := "8998339261536848180")
If an operator already has a type mismatch, an error in an operand can take precedence. Choosing the first error still rejects the expression.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectFolded (fingerprint := "12599045911006142768")
A test subject to the constant-folding restriction is rejected when that restriction applies. Otherwise validation continues with the same local bindings.
:::

:::readable MojoGrimoire.Soundness.CheckReads.afterAny MojoGrimoire.Soundness.CheckReads.copyLastRetry MojoGrimoire.Soundness.CheckReads.copyLast (fingerprint := "17994240135382710469")
A sequence whose second rule never succeeds, from any state, never succeeds. When a value needs an implicit copy that is not allowed, validation runs the expression again without the checks of copies, only to find what else it rejects, and then rejects it; that second run never succeeds. A rule that preserves its state therefore still preserves it, with the same results, when it reports a forbidden copy last.
:::

:::readable MojoGrimoire.Soundness.CheckReads.forIn_unit (fingerprint := "17154028065691958456")
A loop whose body preserves the state preserves it.
:::

:::readable MojoGrimoire.Soundness.CheckDoes (fingerprint := "3611229816296738960")
*Definition: what a rule does.* A postcondition `Q` holds of a validation step `x` from the state `s` when every successful run of `x` from `s` gives a result and a state that satisfy `Q`.
:::

:::readable MojoGrimoire.Soundness.CheckDoes.ofReads MojoGrimoire.Soundness.CheckDoes.bind MojoGrimoire.Soundness.CheckDoes.catchAll MojoGrimoire.Soundness.CheckDoes.never MojoGrimoire.Soundness.CheckDoes.copyLast (fingerprint := "15597882004053135002")
A step that only reads satisfies what it gives at its starting state, with the changes it recorded. Two steps in sequence satisfy what the second gives from every outcome of the first. A step with a handler for its errors satisfies what both the step and the handler give. A step that never succeeds satisfies every postcondition, so a step that reports a forbidden copy last satisfies what the step itself does.
:::
