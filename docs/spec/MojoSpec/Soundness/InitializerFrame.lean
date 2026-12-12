import VersoManual
import MojoGrimoire.Soundness.InitializerFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The parameters and receiver during construction" =>

:::moduleDocs
:::

The receiver has separate storage even when two read-only parameters borrow the same place. Its fields may still be blank while the other parameters already hold values.

:::readable MojoGrimoire.Soundness.receiverEnv MojoGrimoire.Soundness.ReceiverFrame
A live initializer binds `self` to the root of its own cell, which it does not own. The receiver is the first runtime binding. In validation the parameters are in reverse order, with the constructing receiver last. All names are distinct. The frame uses ordinary live flow validation at the stage that checks lifetimes, with no forced checks.
:::

:::readable MojoGrimoire.Soundness.ReceiverFrame.skip MojoGrimoire.Soundness.ReceiverFrame.found MojoGrimoire.Soundness.ReceiverFrame.param MojoGrimoire.Soundness.ReceiverFrame.noAlias MojoGrimoire.Soundness.ReceiverFrame.origins
No ordinary parameter hides `self`. Each name reaches its own binding. Neither the receiver nor any ordinary parameter is a local reference, so a write cannot invalidate any local aliases.
:::

:::readable MojoGrimoire.Soundness.ReceiverFrame.reset MojoGrimoire.Soundness.ReceiverFrame.set
Clearing the record of changes between statements preserves these facts. So does updating the receiver record with the same name, type and access.
:::

:::readable MojoGrimoire.Soundness.ParamCells.receiverValue MojoGrimoire.Soundness.ParamCells.receiverParam MojoGrimoire.Soundness.ParamCells.setReceiver MojoGrimoire.Soundness.destroyOwned_receiver
Each ordinary parameter names a complete value of its declared type. The entry rule also handles a list variable at its root. A scalar parameter names a cell containing a scalar of its type, including a cell passed by `mut`. A write to the separate receiver preserves all parameter cells. When the parameters die, cleanup skips the receiver itself.
:::

:::readable MojoGrimoire.Soundness.ReceiverPathReady.notScalar MojoGrimoire.Soundness.Overwrites.withoutReceiver MojoGrimoire.Soundness.ReceiverFrame.operands
When the receiver has its declared shape and each blank is covered by a pending path, its initialized paths hold whole values. This gives a frame for evaluating operands. The receiver cell cannot hold a scalar, so changes confined to scalar variables leave it intact.
:::

```pins
MojoGrimoire.Soundness.receiverEnv 8469596245421260830

MojoGrimoire.Soundness.ReceiverFrame 2309622869344485668

MojoGrimoire.Soundness.ReceiverFrame.skip 12306619042115644918

MojoGrimoire.Soundness.ReceiverFrame.found 6502229599648356575

MojoGrimoire.Soundness.ReceiverFrame.param 12474374118318617251

MojoGrimoire.Soundness.ReceiverFrame.origins 16589462432666538535

MojoGrimoire.Soundness.ReceiverFrame.reset 10734509384546344481

MojoGrimoire.Soundness.ReceiverFrame.set 16753559145132739192

MojoGrimoire.Soundness.ParamCells.receiverParam 1555426580894789304

MojoGrimoire.Soundness.ParamCells.setReceiver 7435433098167361153

MojoGrimoire.Soundness.destroyOwned_receiver 3793238828981509350

MojoGrimoire.Soundness.ReceiverPathReady.notScalar 17683978876346623347

MojoGrimoire.Soundness.Overwrites.withoutReceiver 14288511762602547976

MojoGrimoire.Soundness.ReceiverFrame.operands 9483059693575808498

MojoGrimoire.Soundness.ParamCells.receiverValue 9570371972554833691

MojoGrimoire.Soundness.ReceiverFrame.noAlias 13529501889242163561
```
