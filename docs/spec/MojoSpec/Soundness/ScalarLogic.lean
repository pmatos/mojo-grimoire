import VersoManual
import MojoGrimoire.Soundness.ScalarLogic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Short-circuit evaluation on scalars" =>

:::moduleDocs (fingerprint := "14809407828569803064")
:::

Scalar conjunction and disjunction evaluate only the operands needed to determine their result.

:::readable MojoGrimoire.Soundness.dropEmptyRead MojoGrimoire.Soundness.destroyScalar (fingerprint := "7311136348853413004")
An empty cleanup schedule and destruction of a complete scalar preserve the execution state. Each operation still charges its fuel and stack depth.
:::

:::readable MojoGrimoire.Soundness.ScalarLogic.logicValue MojoGrimoire.Soundness.ScalarLogic.logicStep (fingerprint := "8775042606879235699")
The truth value of the left operand determines which operand the operation returns. If the left side decides, a located operand is read again. Otherwise the right expression, run from the store that the left one leaves, supplies the result. Both have the same scalar type.
:::

:::readable MojoGrimoire.Soundness.evalLogicScalar (fingerprint := "13395247125842277327")
At any fuel and stack depth, when every function is safe to call with less fuel, successful evaluation of a scalar conjunction or disjunction keeps every cell of the store and returns a scalar of the operand type. Its right operand runs only when the left one does not decide the result.
:::
