import VersoManual
import MojoGrimoire.Soundness.ListMethodFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the receiver and arguments of a list method" =>

:::moduleDocs
:::

Resolve the list receiver, evaluate the scalar argument if present, then change the list. The argument may update scalar locals without changing the receiver.

:::readable MojoGrimoire.Soundness.listMethodRun_plain MojoGrimoire.Soundness.listArgs_plain
`append` and `pop` run as they do beside the methods that destroy the
elements they take out of the list, and evaluate their arguments, which
no element read by reference is among, leaving no temporary to destroy.
:::

:::readable MojoGrimoire.Soundness.evalListMethod MojoGrimoire.Soundness.evalListMethodFrame MojoGrimoire.Soundness.listMethodArg
A list's `append` or `pop` resolves the receiver first, then obtains the scalar operand and carries both into the operation. The receiver is a list variable that is no reference, and operand evaluation preserves the initialized list at the receiver.
:::

:::readable MojoGrimoire.Soundness.evalAppendFrame MojoGrimoire.Soundness.evalPopLastFrame MojoGrimoire.Soundness.evalPopIndexFrame
Append yields `None`. Pop yields the selected scalar element, or `None` when its result is discarded. Other changes come only from the scalar operands.
:::

```pins
MojoGrimoire.Soundness.evalListMethod 15568914906813245916

MojoGrimoire.Soundness.evalListMethodFrame 6896798009000430766

MojoGrimoire.Soundness.listMethodArg 16606005374464102207

MojoGrimoire.Soundness.evalAppendFrame 9597375720877996439

MojoGrimoire.Soundness.evalPopLastFrame 806080880161722685

MojoGrimoire.Soundness.evalPopIndexFrame 12505004495736142767

MojoGrimoire.Soundness.listMethodRun_plain 9251692501396645190

MojoGrimoire.Soundness.listArgs_plain 7836631947188715535
```
