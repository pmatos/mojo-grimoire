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
This holds for every element comparison operation because neither
method calls it.
:::

:::readable MojoGrimoire.Soundness.ListReceiver MojoGrimoire.Soundness.evalListMethod MojoGrimoire.Soundness.evalListMethodFrame MojoGrimoire.Soundness.listMethodArg
A list's `append` or `pop` resolves the receiver first, then obtains the scalar operand and carries both into the operation. The receiver is a writable list variable that is no reference, and operand evaluation preserves the initialized list at the receiver.
:::

:::readable MojoGrimoire.Soundness.evalAppendFrame MojoGrimoire.Soundness.evalPopLastFrame MojoGrimoire.Soundness.evalPopIndexFrame
Append yields `None`. Pop yields the selected scalar element, or `None` when its result is discarded. Other changes come only from the scalar operands.
:::

```pins
MojoGrimoire.Soundness.ListReceiver 1366180874255324155

MojoGrimoire.Soundness.evalListMethod 15568914906813245916

MojoGrimoire.Soundness.evalListMethodFrame 14139024926745334584

MojoGrimoire.Soundness.listMethodArg 15547835360812840971

MojoGrimoire.Soundness.evalAppendFrame 15328854532422557217

MojoGrimoire.Soundness.evalPopLastFrame 4634677027736839787

MojoGrimoire.Soundness.evalPopIndexFrame 3092079639233363455

MojoGrimoire.Soundness.listMethodRun_plain 11009101880981046806

MojoGrimoire.Soundness.listArgs_plain 7836631947188715535
```
