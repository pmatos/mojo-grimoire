import VersoManual
import MojoGrimoire.Soundness.InitializerEffectCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operations during construction" =>

:::moduleDocs
:::

An initializer can call a function on its ordinary parameters while parts of its receiver are still blank.

:::readable MojoGrimoire.Soundness.ReceiverFrame.callVars MojoGrimoire.Soundness.ReceiverFrame.scalar
No parameter in this frame is an alias, including the receiver. When the ordinary parameters are scalars with ordinary names, every binding other than `self` is an integer or Boolean variable.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.free MojoGrimoire.Soundness.ReceiverFree.operand
An expression independent of the receiver that calls only ordinary functions does not invoke a struct operation. It belongs to the scalar operand grammar with no struct borrows.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.checked
With ordinary scalar parameters and functions in the shared fragment, successful validation derives the scalar typing of this expression. In particular, each mutable argument must be a variable that may change, and two mutable arguments must reach distinct roots. Only the record of changes may grow.
:::

```pins
MojoGrimoire.Soundness.ReceiverFrame.callVars 2477009231054764691

MojoGrimoire.Soundness.ReceiverFrame.scalar 18370380201446578390

MojoGrimoire.Soundness.ReceiverFree.free 2110930570473570926

MojoGrimoire.Soundness.ReceiverFree.operand 10622694205793691571

MojoGrimoire.Soundness.ReceiverFree.checked 5950775433178637825
```
