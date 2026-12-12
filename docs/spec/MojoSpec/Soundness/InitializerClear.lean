import VersoManual
import MojoGrimoire.Soundness.InitializerClear
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments after clearing the receiver" =>

:::moduleDocs
:::

An initializer returning a construction can clear the previous receiver before evaluating the arguments when none of them reads `self`.

:::readable MojoGrimoire.Soundness.ReceiverFrame.find_other MojoGrimoire.Soundness.ReceiverFrame.roots MojoGrimoire.Soundness.ReceiverFrame.changeable MojoGrimoire.Soundness.ReceiverFrame.forwarded
Changing which parts of the receiver are initialized preserves every other binding. Variables still reach the same roots, so arguments passed by `mut` remain distinct and writable. A borrowed struct parameter or one of its fields can still be passed on as a borrow.
:::

:::readable MojoGrimoire.Soundness.placeRoot_reads MojoGrimoire.Soundness.ScalarTypedAs.withReceiver MojoGrimoire.Soundness.ArgsRun.withReceiver
Reading a field counts as reading its root variable. If an expression never reads `self`, including in indices, nested calls and explicit constructions, changing which parts of `self` are initialized preserves its type. No local reference can hide a read of the receiver. The arguments of such a call still run at their parameter types, even with the entire receiver blank.
:::

```pins
MojoGrimoire.Soundness.ReceiverFrame.find_other 9681450196971206334

MojoGrimoire.Soundness.ReceiverFrame.roots 9729196747876622254

MojoGrimoire.Soundness.ReceiverFrame.changeable 17935066775421642069

MojoGrimoire.Soundness.ReceiverFrame.forwarded 14094642749609606749

MojoGrimoire.Soundness.placeRoot_reads 9514314985036218097

MojoGrimoire.Soundness.ScalarTypedAs.withReceiver 16634835838199330626

MojoGrimoire.Soundness.ArgsRun.withReceiver 13807764221546500445
```
