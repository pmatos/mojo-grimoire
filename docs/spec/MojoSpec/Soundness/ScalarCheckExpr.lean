import VersoManual
import MojoGrimoire.Soundness.ScalarCheckExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of scalar expressions" =>

:::moduleDocs
:::

In a comparison such as `x + 1 < y`, addition must produce an integer before the comparison can produce a Boolean. The same typing rules apply when expressions are nested inside logical operands.

:::readable MojoGrimoire.Soundness.ScalarCheck.sameScalar MojoGrimoire.Soundness.ScalarCheck.scalarRightParam
A non-logical operator overloaded on an integer literal requires an Int right operand. The other scalar operators use the type of the right-hand expression directly. The rule for a logical operation on two values of the same struct type applies only to structs.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.leftTestReads MojoGrimoire.Soundness.ScalarCheck.requireCopyReads
Testing a left operand of the fragment, and requiring an implicit copy can each make the expression invalid. When both uses are valid, they preserve the state of local variables.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryOperandReads
The operator’s calling convention determines how the right operand is used. When that use preserves the local state but the changes it records, the two operand types determine the result according to the built-in binary typing rule.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.sourceLogicTemps
In an ordinary scalar source scope there are no reserved temporary bindings. A short-circuit expression written without explicit destructions needs no temporary cleanup. When a literal decides it, the flow rule already has the result from the left operand.
:::

:::readable MojoGrimoire.Soundness.scalarBinaryReads
Loading scalar operands after their evaluation requires no further destruction. A valid binary expression has the result type determined by its operation and the types of its two operands. Short-circuiting affects which values are evaluated at run time, while the types of both operands still have to fit.
:::

:::readable MojoGrimoire.Soundness.checkedFieldArg MojoGrimoire.Soundness.checkedScalarExpr
Take a program in the fragment of struct parameters. The local scope contains ordinary names for scalar variables, references, list variables and read-only struct parameters. Suppose an expression or argument uses references and lists only where this fragment allows. If validation succeeds in either phase, even on an unreachable path, its type follows from its syntax, the local bindings, the field declarations and the signatures of the functions it calls. Where ownership is validated, the variables it uses are initialized. For a read of a struct field, the local scope identifies its read-only root. Validation preserves the entire local state apart from the changes it records, in both reference modes and at every stage of flow validation.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.sameScalar 6713092809532643502

MojoGrimoire.Soundness.ScalarCheck.scalarRightParam 4020213476820692971

MojoGrimoire.Soundness.ScalarCheck.leftTestReads 10653082469856476981

MojoGrimoire.Soundness.ScalarCheck.requireCopyReads 4358917686487421367

MojoGrimoire.Soundness.ScalarCheck.binaryOperandReads 17140024704407322833

MojoGrimoire.Soundness.ScalarCheck.sourceLogicTemps 12089545263973382115

MojoGrimoire.Soundness.scalarBinaryReads 2870187343225381528

MojoGrimoire.Soundness.checkedFieldArg 13297790727894340276

MojoGrimoire.Soundness.checkedScalarExpr 3994774611484399434
```
