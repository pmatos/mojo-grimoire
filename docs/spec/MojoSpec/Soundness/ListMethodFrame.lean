import VersoManual
import MojoGrimoire.Soundness.ListMethodFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the receiver and arguments of a list method" =>

:::moduleDocs (fingerprint := "16339455699015799605")
:::

Resolve the list receiver, evaluate the scalar argument if present, then change the list. The argument may update scalar locals without changing the receiver.

:::readable MojoGrimoire.Soundness.evalListMethod MojoGrimoire.Soundness.evalListMethodFrame MojoGrimoire.Soundness.listMethodArg (fingerprint := "10417095429974172620")
A list method that is no operator method resolves the receiver first, then obtains the scalar operand and carries both into the operation. Operand evaluation preserves the initialized list at the receiver.
:::

:::readable MojoGrimoire.Soundness.evalAppendFrame MojoGrimoire.Soundness.evalPopLastFrame MojoGrimoire.Soundness.evalPopIndexFrame (fingerprint := "6976483017609552326")
Append yields `None`. Pop yields the selected scalar element, or `None` when its result is discarded. Other changes come only from the scalar operands.
:::
