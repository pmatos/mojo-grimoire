import VersoManual
import MojoGrimoire.Soundness.InitializerRestrict
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Typing an expression without the receiver" =>

:::moduleDocs
:::

An initializer may use ordinary parameters to compute a value while some fields of `self` are still blank. An expression independent of the receiver needs only the ordinary parameters for its typing.

:::readable MojoGrimoire.Soundness.ReceiverFrame.findOrdinary MojoGrimoire.Soundness.ReceiverFrame.roots MojoGrimoire.Soundness.ReceiverFrame.changeable
Removing the receiver leaves lookup of each other name unchanged. Every name still reaches the same root, so distinct mutable arguments stay distinct. Each ordinary variable passed by `mut` may still be changed.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.restrict
A scalar expression in this grammar retains its type when the receiver is removed. Each argument of a call has its own typing derivation because a scalar parameter cannot take a forwarded struct borrow.
:::

```pins
MojoGrimoire.Soundness.ReceiverFrame.findOrdinary 4125170775774990308

MojoGrimoire.Soundness.ReceiverFrame.roots 10256726854948587836

MojoGrimoire.Soundness.ReceiverFrame.changeable 42780029372781648

MojoGrimoire.Soundness.ReceiverFree.restrict 6532134957175618763
```
