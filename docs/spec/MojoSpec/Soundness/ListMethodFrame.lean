import VersoManual
import MojoGrimoire.Soundness.ListMethodFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the receiver and arguments of a list method" =>

:::moduleDocs (fingerprint := "4056178328339087898")
:::

Resolve the list receiver, evaluate the scalar argument if present, then change the list. The argument may update scalar locals without changing the receiver.

:::readable MojoGrimoire.Soundness.evalListMethod MojoGrimoire.Soundness.evalListMethodFrame MojoGrimoire.Soundness.listMethodArg (fingerprint := "2480728036573711824")
A list method that is no operator method resolves the receiver first, then obtains the scalar operand and carries both into the operation. The receiver is a list variable that is no reference, and operand evaluation preserves the initialized list at the receiver.
:::

:::readable MojoGrimoire.Soundness.evalAppendFrame MojoGrimoire.Soundness.evalPopLastFrame MojoGrimoire.Soundness.evalPopIndexFrame (fingerprint := "17747360489400220973")
Append yields `None`. Pop yields the selected scalar element, or `None` when its result is discarded. Other changes come only from the scalar operands.
:::
