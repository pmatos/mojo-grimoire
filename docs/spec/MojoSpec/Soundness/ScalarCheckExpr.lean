import VersoManual
import MojoGrimoire.Soundness.ScalarCheckExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of scalar expressions" =>

:::moduleDocs (fingerprint := "12831654354899774964")
:::

In a comparison such as `x + 1 < y`, addition must produce an integer before the comparison can produce a Boolean. The same typing rules apply when expressions are nested inside logical operands.

:::readable MojoGrimoire.Soundness.ScalarCheck.sameScalar MojoGrimoire.Soundness.ScalarCheck.scalarRightParam (fingerprint := "1002336199002057102")
A non-logical operator overloaded on an integer literal requires an Int right operand. The other scalar operators use the type of the right-hand expression directly. The rule for a logical operation on two values of the same struct type applies only to structs.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.leftTestReads MojoGrimoire.Soundness.ScalarCheck.requireCopyReads (fingerprint := "8376161794616595896")
Testing the left operand, in a program with no structs, and requiring an implicit copy can each make the expression invalid. When both uses are valid, they preserve the state of local variables.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryOperandReads (fingerprint := "891390957103405398")
The operator’s calling convention determines how the right operand is used. When that use preserves the local state but the changes it records, the two operand types determine the result according to the built-in binary typing rule.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.sourceLogicTemps (fingerprint := "1089894619584001721")
In an ordinary scalar source scope there are no reserved temporary bindings. A short-circuit expression written without explicit destructions requires only the normal validation of its right operand at that point.
:::

:::readable MojoGrimoire.Soundness.scalarBinaryReads (fingerprint := "7974963266870385976")
Loading scalar operands after their evaluation requires no further destruction. A valid binary expression has the result type determined by its operation and the types of its two operands. Short-circuiting affects which values are evaluated at run time, while the types of both operands still have to fit.
:::

:::readable MojoGrimoire.Soundness.checkedScalarExpr (fingerprint := "8414505758455146138")
In a program of the fragment of list locals and a scope of variables with ordinary names, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, for an expression that avoids the list variables, in either phase of validation, whether or not it is reachable, every valid scalar expression has the type derived from its syntax, its variable bindings and the parameter and result types of the functions it calls, and where ownership is validated its variables are initialized. Its validation preserves the entire local state but the changes it records, in both reference modes and at every stage of flow validation.
:::
