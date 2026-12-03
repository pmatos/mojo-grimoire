import VersoManual
import MojoGrimoire.Soundness.ScalarEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Preservation of scalar expression types" =>

:::moduleDocs (fingerprint := "3858021168863177931")
:::

:::readable MojoGrimoire.Soundness.ScalarEval.testedScalar MojoGrimoire.Soundness.ScalarEval.unaryStep (fingerprint := "9342107805278643856")
Unary negation and testing a place read the argument directly. A truth test of a computed scalar evaluates the intermediate result and destroys it after testing. Each path gives the result type the checker assigns.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.loadPair MojoGrimoire.Soundness.ScalarEval.arithmeticStep (fingerprint := "3479254560757062363")
An arithmetic operation or comparison evaluates both operands, loads their values in order and applies the interpreter operation to them. Each load preserves the machine, including the value of the other operand.
:::

:::readable MojoGrimoire.Soundness.ScalarEval.logicTypes (fingerprint := "14251687675433864193")
When the checker accepts a scalar conjunction or disjunction, both operands have the result type.
:::

:::readable MojoGrimoire.Soundness.evalScalarTyped (fingerprint := "788845020206450634")
Given its typing derivation and a frame with live variable roots, a scalar expression can be evaluated at any fuel and available stack depth. Success preserves the machine and gives a value of its checked type. An insufficient budget gives the resource error. The theorem covers values, delayed operands and results.
:::
