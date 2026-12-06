import VersoManual
import MojoGrimoire.Soundness.ScalarEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Preservation of scalar expression types" =>

:::moduleDocs (fingerprint := "16117954375864672229")
:::

Evaluation preserves the type of a scalar expression. It may call functions, which add cells to the store and may overwrite the scalars of variables passed `mut` with others of the same types, but it keeps every other cell it starts from.

:::readable MojoGrimoire.Soundness.ScalarEval.ofValue (fingerprint := "16361095781351094102")
An expression that is neither a place nor a call gives its value as its result and its operand, so its value alone decides it.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.testedScalar MojoGrimoire.Soundness.ScalarEval.unaryStep (fingerprint := "4456059009978963783")
Unary negation and testing a place read their argument directly. A truth test of a computed scalar evaluates the intermediate value and destroys it after testing. Each path returns a value of the operator’s result type.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.arithmeticStep (fingerprint := "13094024347305831306")
An arithmetic operation or comparison on well-typed scalar operands gives a value of its type, by the order of evaluation of such an operation: the right operand may call a function, which overwrites the store, so the left operand still holds a value of its type when both are read from the store the right one leaves.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.logicTypes (fingerprint := "14251687675433864193")
In a valid scalar conjunction or disjunction, both operands have the result type.
:::

:::readable MojoGrimoire.Soundness.evalScalarTyped (fingerprint := "8763444671352168991")
When every function is safe to call with less fuel, in a scalar frame, where each local has its own cell in the store, successful evaluation of a well-typed scalar expression overwrites the store for the variables of the frame and returns a value of its type; a call gives back a value of its function's result type, and the standard library's `len` of an `Int` gives an `Int`. A conjunction or disjunction runs in the order of `and` and `or`: its left operand is read before its right one runs, which runs only when the left one does not decide. Otherwise the step or stack-depth budget is exhausted. This property holds for values, delayed operands and results.
:::
