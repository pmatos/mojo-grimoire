import VersoManual
import MojoGrimoire.Soundness.ScalarEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Preservation of scalar expression types" =>

:::moduleDocs (fingerprint := "3858021168863177931")
:::

Evaluation preserves the type of a scalar expression and the state from which it was read.

:::readable MojoGrimoire.Soundness.ScalarEval.testedScalar MojoGrimoire.Soundness.ScalarEval.unaryStep (fingerprint := "9342107805278643856")
Unary negation and testing a place read their argument directly. A truth test of a computed scalar evaluates the intermediate value and destroys it after testing. Each path returns a value of the operator’s result type.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.loadPair MojoGrimoire.Soundness.ScalarEval.arithmeticStep (fingerprint := "3479254560757062363")
An arithmetic operation or comparison locates both operands, then loads their values in order and applies the operator. Loading one preserves the available value of the other.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.logicTypes (fingerprint := "14251687675433864193")
In a valid scalar conjunction or disjunction, both operands have the result type.
:::

:::readable MojoGrimoire.Soundness.evalScalarTyped (fingerprint := "788845020206450634")
In a frame with live variable roots, successful evaluation of a well-typed scalar expression preserves the execution state and returns a value of its type. Otherwise the step or stack-depth budget is exhausted. This property holds for values, delayed operands and results.
:::
