import VersoManual
import MojoGrimoire.Soundness.InitializerEffectCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operations during construction" =>

:::moduleDocs
:::

A call can use `self.first` once an earlier assignment has filled it, even while `self.last` is still blank.

:::readable MojoGrimoire.Soundness.InitializerExpr MojoGrimoire.Soundness.InitializerExpr.operand MojoGrimoire.Soundness.InitializerExpr.noIndex
Scalar expressions here combine integer and Boolean literals, ordinary variables and scalar fields of the receiver. Operators and calls to ordinary functions can nest. An argument to a mutable parameter cannot itself be a field. These expressions are operands in the shared fragment and never index a list.
:::

:::readable MojoGrimoire.Soundness.ReceiverFrame.callVars MojoGrimoire.Soundness.ReceiverFrame.scalar
No parameter in this frame is an alias, including the receiver. When the ordinary parameters are scalars with ordinary names, every binding other than `self` is an integer or Boolean variable.
:::

:::readable MojoGrimoire.Soundness.InitializerExpr.checked
With ordinary scalar parameters and functions in the shared fragment, successful validation derives the scalar typing of this expression. Each receiver field read requires initialization of that path. Each mutable argument must be a variable that may change, and two mutable arguments must reach distinct roots. Only the record of changes may grow.
:::

```pins
MojoGrimoire.Soundness.ReceiverFrame.callVars 1361179204428210650

MojoGrimoire.Soundness.ReceiverFrame.scalar 18370380201446578390

MojoGrimoire.Soundness.InitializerExpr 1419652762098752255

MojoGrimoire.Soundness.InitializerExpr.operand 6209829398355976186

MojoGrimoire.Soundness.InitializerExpr.noIndex 6394942155768154465

MojoGrimoire.Soundness.InitializerExpr.checked 4531021351377465474
```
