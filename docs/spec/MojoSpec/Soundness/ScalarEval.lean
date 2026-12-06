import VersoManual
import MojoGrimoire.Soundness.ScalarEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Preservation of scalar expression types" =>

:::moduleDocs (fingerprint := "9357992628978512343")
:::

Evaluation preserves the type of a scalar expression. It may call functions, which add cells to the store and may overwrite the scalars of variables passed `mut` with others of the same types, but it keeps every other cell it starts from.

:::readable MojoGrimoire.Soundness.ScalarEval.ofValue (fingerprint := "16361095781351094102")
An expression that is neither a place nor a call gives its value as its result and its operand, so its value alone decides it.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.testedScalar MojoGrimoire.Soundness.ScalarEval.unaryStep (fingerprint := "4456059009978963783")
Unary negation and testing a place read their argument directly. A truth test of a computed scalar evaluates the intermediate value and destroys it after testing. Each path returns a value of the operator’s result type.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.loadPair MojoGrimoire.Soundness.ScalarEval.arithmeticStep (fingerprint := "8278750170189016220")
An arithmetic operation or comparison locates both operands, left to right, then loads their values in order and applies the operator. The right operand may call a function, which overwrites the store, so the left operand still holds a value of its type when it is loaded. Loading one preserves the available value of the other.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.logicTypes (fingerprint := "14251687675433864193")
In a valid scalar conjunction or disjunction, both operands have the result type.
:::

:::readable MojoGrimoire.Soundness.evalScalarTyped (fingerprint := "8763444671352168991")
When every function is safe to call with less fuel, in a scalar frame, where each local has its own cell in the store, successful evaluation of a well-typed scalar expression overwrites the store for the variables of the frame and returns a value of its type; a call gives back a value of its function's result type. Otherwise the step or stack-depth budget is exhausted. This property holds for values, delayed operands and results.
:::
