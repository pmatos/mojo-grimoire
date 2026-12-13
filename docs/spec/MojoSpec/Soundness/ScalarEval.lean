import VersoManual
import MojoGrimoire.Soundness.ScalarEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Preservation of scalar expression types" =>

:::moduleDocs
:::

Evaluation preserves the type of an expression, and a construction gives a whole value of its struct. A call may allocate cells and overwrite scalars, including permitted fields, with others of the same types. For example, an operand located at a field before a later call still has its declared type when loaded after the call.

:::readable MojoGrimoire.Soundness.ScalarEval.ofValue
An expression that is neither a place nor a call gives its value as its result and its operand, so its value alone decides it.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.testedScalar MojoGrimoire.Soundness.ScalarEval.unaryStep
Unary negation and testing a place read their argument directly. A truth test of a computed scalar evaluates the intermediate value and destroys it after testing. Each path returns a value of the operator’s result type.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.arithmeticStep
An arithmetic operation or comparison on well-typed scalar operands gives a value of its type, and overwrites the store for the variables. The proof follows the order of evaluation of such an operation: the right operand may call a function, which overwrites the store, and the left operand still holds a value of its type there.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.logicTypes
In a valid scalar conjunction or disjunction, both operands have the result type.
:::

:::readable MojoGrimoire.Soundness.CallSite MojoGrimoire.Soundness.CallSteps MojoGrimoire.Soundness.CallSteps.below MojoGrimoire.Soundness.CallSteps.argument
A call may occur directly, in a unary or binary operand, in a list index or in another call’s arguments. For each ordinary call and explicit initializer that occurs, the rule for entering a body may assume the evaluation property for its arguments. It must establish the result and permitted changes of the call itself. The expression rules then give the result, operand and, for scalars, the value. The same rule applies within each operand and argument. Expressions with no calls need no such assumptions.
:::

:::readable MojoGrimoire.Soundness.evalTypedAt
The same expression rules apply to ordinary calls with scalar roots and calls with field borrows. Each expression respects the field permissions of its frame. A mutable parameter can name a whole struct, a nested struct or a scalar field. A read of the parameter follows its full path. Subsequent operands start in the store left by the preceding ones, including any permitted changes.
:::

:::readable MojoGrimoire.Soundness.evalTyped MojoGrimoire.Soundness.evalScalarTyped
For mutable scalar roots, when functions and eligible initializers are safe to call with less fuel, in a scalar frame, where each local has a cell in the store, successful evaluation of a well-typed expression overwrites the store for the variables of the frame and returns a value of its type; a read through a reference gives the scalar in the cell it points at, a field read gives the scalar in the field, a construction gives a whole value of its struct, a call gives back a value of its function's result type, and the standard library's `len` of an `Int` or of a list variable gives an `Int`. The proof of a conjunction or disjunction follows the order of `and` and `or`. Otherwise the step or stack-depth budget is exhausted, or an index is out of bounds. This property holds for values, delayed operands and results.
:::

```pins
MojoGrimoire.Soundness.ScalarEval.ofValue 13017903746748582717

MojoGrimoire.Soundness.ScalarEval.testedScalar 17039348917731952564

MojoGrimoire.Soundness.ScalarEval.unaryStep 7252240348686159584

MojoGrimoire.Soundness.ScalarEval.arithmeticStep 6439638940269105251

MojoGrimoire.Soundness.ScalarEval.logicTypes 14251687675433864193

MojoGrimoire.Soundness.evalTyped 807915919603895353

MojoGrimoire.Soundness.evalScalarTyped 8743237548363641016

MojoGrimoire.Soundness.CallSite 179375761862245952

MojoGrimoire.Soundness.CallSteps 7254336088823252566

MojoGrimoire.Soundness.CallSteps.below 9680412824320999211

MojoGrimoire.Soundness.CallSteps.argument 234957710834770010

MojoGrimoire.Soundness.evalTypedAt 18013028434465076295
```
