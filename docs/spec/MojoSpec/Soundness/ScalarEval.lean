import VersoManual
import MojoGrimoire.Soundness.ScalarEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Preservation of scalar expression types" =>

:::moduleDocs
:::

Evaluation preserves the type of an expression, and a construction gives a whole value of its struct. It may call functions, which add cells to the store and may overwrite the scalars of variables passed `mut` with others of the same types, but it keeps every other cell it starts from.

:::readable MojoGrimoire.Soundness.ScalarEval.ofValue
An expression that is neither a place nor a call gives its value as its result and its operand, so its value alone decides it.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.testedScalar MojoGrimoire.Soundness.ScalarEval.unaryStep
Unary negation and testing a place read their argument directly. A truth test of a computed scalar evaluates the intermediate value and destroys it after testing. Each path returns a value of the operator’s result type.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.arithmeticStep
An arithmetic operation or comparison on well-typed scalar operands gives a value of its type, and overwrites the store for the variables. The proof follows the order of evaluation of such an operation: the right operand may call a function, which overwrites the store, and the left operand still holds a value of its type there.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.shortLogic MojoGrimoire.Soundness.ScalarEval.logicTypes
In a valid scalar conjunction or disjunction, both operands have the result type. A literal left operand that decides the result supplies this value without reading the right operand.
:::

:::readable MojoGrimoire.Soundness.evalTyped MojoGrimoire.Soundness.evalScalarTyped
When functions and eligible initializers are safe to call with less fuel, in a scalar frame, where each local has a cell in the store, successful evaluation of a well-typed expression overwrites the store for the variables of the frame and returns a value of its type; a read through a reference gives the scalar in the cell it points at, a field read gives the scalar in the field, a construction gives a whole value of its struct, a call gives back a value of its function's result type, and the standard library's `len` of an `Int` or of a list variable gives an `Int`. The proof of a conjunction or disjunction follows the order of `and` and `or`. Otherwise the step or stack-depth budget is exhausted, or an index is out of bounds. This property holds for values, delayed operands and results.
:::

```pins
MojoGrimoire.Soundness.ScalarEval.ofValue 481753218831423601

MojoGrimoire.Soundness.ScalarEval.testedScalar 17039348917731952564

MojoGrimoire.Soundness.ScalarEval.unaryStep 2026194914495679263

MojoGrimoire.Soundness.ScalarEval.arithmeticStep 14490097212878071610

MojoGrimoire.Soundness.ScalarEval.logicTypes 14251687675433864193

MojoGrimoire.Soundness.evalTyped 807915919603895353

MojoGrimoire.Soundness.evalScalarTyped 8743237548363641016

MojoGrimoire.Soundness.ScalarEval.shortLogic 3948288571152467214
```
