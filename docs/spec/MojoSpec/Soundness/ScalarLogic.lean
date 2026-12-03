import VersoManual
import MojoGrimoire.Soundness.ScalarLogic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Short-circuit evaluation on scalars" =>

:::moduleDocs (fingerprint := "5787348635373141507")
:::

:::readable MojoGrimoire.Soundness.dropEmptyRead MojoGrimoire.Soundness.destroyScalar (fingerprint := "7311136348853413004")
Dropping an empty schedule and destroying a complete scalar preserve the machine. The interpreter still charges their fuel and stack depth.
:::

:::readable MojoGrimoire.Soundness.ScalarLogic.logicValue MojoGrimoire.Soundness.ScalarLogic.logicStep (fingerprint := "8449221983193689443")
The truth value of the left operand determines which operand the operation returns. If the left side decides, a located operand is read again. Otherwise the right expression supplies the result. Both have the same scalar type.
:::

:::readable MojoGrimoire.Soundness.evalLogicScalar (fingerprint := "1053377034726187500")
The interpreter evaluates a scalar conjunction or disjunction at any fuel and stack depth. Successful evaluation leaves the machine unchanged and returns a scalar of the operand type.
:::
