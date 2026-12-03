import VersoManual
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inspecting scalar operand forms" =>

:::moduleDocs (fingerprint := "13257825323291623896")
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.formTyReads MojoGrimoire.Soundness.ScalarCheck.operandTyReads (fingerprint := "3894612221001315250")
Inspecting a scalar expression to predict its operand type only reads the frame. An unknown variable can leave this prediction absent. Checking the expression itself determines its accepted type.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarEmptyList MojoGrimoire.Soundness.ScalarCheck.scalarBoolTest MojoGrimoire.Soundness.ScalarCheck.scalarOperandFit MojoGrimoire.Soundness.ScalarCheck.scalarHeldCopy MojoGrimoire.Soundness.ScalarCheck.scalarHeldLeft MojoGrimoire.Soundness.ScalarCheck.scalarKeepsBefore (fingerprint := "1750675570074304648")
A scalar operand is neither a list literal nor an inserted call of a struct test method. It carries no list elements that need copies and takes none of the special comparison paths for converting a list literal.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBoolRhsMisfit MojoGrimoire.Soundness.ScalarCheck.scalarReturnsRef MojoGrimoire.Soundness.ScalarCheck.scalarCopiedValue (fingerprint := "256183299669759642")
The scalar right operand cannot trigger the diagnostic for a Boolean compared with a list literal. A scalar expression does not return a reference from a call. Inspecting whether a logical operator copies its operand returns a flag without changing the state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.candidateReads MojoGrimoire.Soundness.ScalarCheck.scalarLackingReads MojoGrimoire.Soundness.ScalarCheck.scalarLeftLacks (fingerprint := "11708281026855826338")
Searching the syntax of a nested logical operation for a missing truth conversion inspects its operands without changing the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBeforeMisfit MojoGrimoire.Soundness.ScalarCheck.scalarOperandMisfit (fingerprint := "17769088500514847517")
Both paths for predicting an operator mismatch read the same frame throughout. A predicted mismatch affects which error is reported if an operand is rejected.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarByRef MojoGrimoire.Soundness.ScalarCheck.scalarReadsSelf (fingerprint := "9116069702848572872")
Choosing how to read a scalar operand and whether the receiver of an arithmetic operator is read by reference preserves the checker state.
:::
