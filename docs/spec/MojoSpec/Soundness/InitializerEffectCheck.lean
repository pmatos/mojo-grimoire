import VersoManual
import MojoGrimoire.Soundness.InitializerEffectCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operations during construction" =>

:::moduleDocs
:::

A call can use `self.first` once an earlier assignment has filled it, even while `self.last` is still blank.

:::readable MojoGrimoire.Soundness.InitializerExpr MojoGrimoire.Soundness.InitializerExpr.operand MojoGrimoire.Soundness.initializerArg_noIndex
Scalar expressions here combine integer and Boolean literals, ordinary variables and scalar fields of the receiver or a borrowed parameter. Operators and calls to ordinary functions can nest. An argument to a mutable parameter cannot itself be a field. These expressions are operands in the shared fragment and never index a list.
:::

:::readable MojoGrimoire.Soundness.initializerBorrow_false MojoGrimoire.Soundness.opActuals_of_initializer
An argument such as `left.n` can supply a scalar value. Forwarding `left` itself instead requires a read-only struct parameter in the corresponding position. A forwarded struct can also be a field of a borrowed parameter.
:::

:::readable MojoGrimoire.Soundness.ReceiverFrame.readOnlyRoot MojoGrimoire.Soundness.ReceiverFrame.callVars MojoGrimoire.Soundness.ReceiverFrame.scalar
The receiver is still under construction. Every other struct root denotes a read-only parameter and can be forwarded. The remaining variables are integers or Booleans.
:::

:::readable MojoGrimoire.Soundness.InitializerExpr.checked
With ordinary parameter names and functions in the shared fragment, successful validation derives the scalar typing of this expression. Each ordinary call takes its signature from the function it names. Each receiver field read requires initialization of that path. Each mutable argument must be a variable that may change, and two mutable arguments must reach distinct roots. Only the record of changes may grow.
:::

```pins
MojoGrimoire.Soundness.InitializerExpr 9358419280326743925

MojoGrimoire.Soundness.InitializerExpr.operand 11108471880910845589

MojoGrimoire.Soundness.initializerArg_noIndex 10447892699299644488

MojoGrimoire.Soundness.initializerBorrow_false 1841525579841244847

MojoGrimoire.Soundness.opActuals_of_initializer 10214962954068557536

MojoGrimoire.Soundness.ReceiverFrame.readOnlyRoot 3943857264678813138

MojoGrimoire.Soundness.ReceiverFrame.callVars 14408229684909016900

MojoGrimoire.Soundness.ReceiverFrame.scalar 4392951570415535141

MojoGrimoire.Soundness.InitializerExpr.checked 4368896193932055871
```
