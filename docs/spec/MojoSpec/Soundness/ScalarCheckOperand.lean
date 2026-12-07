import VersoManual
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types and uses of scalar operands" =>

:::moduleDocs (fingerprint := "7682832496520701823")
:::

An operator can use the form of an operand to select a typing rule. An integer literal, a variable and a nested expression can supply different information before the whole expression has a type.

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarGetterCleanup MojoGrimoire.Soundness.ScalarCheck.scalarGettersCleanup MojoGrimoire.Soundness.ScalarCheck.scalarExprDrops MojoGrimoire.Soundness.ScalarCheck.scalarExprsDrops MojoGrimoire.Soundness.ScalarCheck.scalarExprModes (fingerprint := "8870693319304016518")
A scalar operand, or a list of them such as the arguments of a call, contains no explicit destructions. Evaluating a scalar or a list of scalar operands leaves no getter cleanup to perform. When no call of a scalar expression runs code of a struct, delaying the read, retaining an argument, or assigning directly to a destination preserves the outcome for it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.formTyReads MojoGrimoire.Soundness.ScalarCheck.operandTyReads (fingerprint := "3894612221001315250")
Looking at an operand’s form can establish a candidate type using the variables currently in scope. An undeclared variable can leave that type undetermined. Only successful validation establishes the expression’s type.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarEmptyList MojoGrimoire.Soundness.ScalarCheck.testOperand_none MojoGrimoire.Soundness.ScalarCheck.boolTest_free MojoGrimoire.Soundness.ScalarCheck.scalarOperandFit MojoGrimoire.Soundness.ScalarCheck.scalarHeldCopy MojoGrimoire.Soundness.ScalarCheck.scalarHeldLeft MojoGrimoire.Soundness.ScalarCheck.scalarKeepsBefore (fingerprint := "2916699603224071407")
Scalar operands contain integer and Boolean literals, variables, calls with scalar arguments and operators. They have no list elements to convert or copy. A call named like the test of a struct by its `__bool__`, `S.__bool__(e)`, when the program declares no struct `S`, has no struct test to validate: it is an ordinary call. That is so of every such call that runs no code of a struct.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBoolRhsMisfit MojoGrimoire.Soundness.ScalarCheck.scalarReturnsRef MojoGrimoire.Soundness.ScalarCheck.scalarCopiedValue (fingerprint := "6343867582276336487")
A scalar right operand cannot produce the diagnostic for a Boolean compared with a list literal. In a program of the fragment of list locals, a scalar expression none of whose calls runs code of a struct has no result borrowed from a call. Determining whether a logical operator copies its operand preserves the state of local variables.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.candidateReads MojoGrimoire.Soundness.ScalarCheck.scalarLackingReads MojoGrimoire.Soundness.ScalarCheck.scalarLeftLacks (fingerprint := "11708281026855826338")
In a nested logical expression, operand forms determine whether a required truth conversion is missing. Finding that error does not consume any operand.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBeforeMisfit MojoGrimoire.Soundness.ScalarCheck.scalarOperandMisfit (fingerprint := "17769088500514847517")
The forms on either side of an operator can reveal a type mismatch before both operand types are known. This affects which error takes precedence and preserves the facts about the variables in scope.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarByRef MojoGrimoire.Soundness.ScalarCheck.scalarReadsSelf (fingerprint := "9116069702848572872")
Selecting a reference or value use of a scalar, including the receiver of an arithmetic operator, preserves the state of local variables.
:::
