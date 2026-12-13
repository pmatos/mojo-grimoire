import VersoManual
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types and uses of scalar operands" =>

:::moduleDocs
:::

An operator can use the form of an operand to select a typing rule. An integer literal, a variable and a nested expression can supply different information before the whole expression has a type.

:::readable MojoGrimoire.Soundness.ScalarCheck.placeDrops_fields MojoGrimoire.Soundness.ScalarCheck.scalarGetterCleanup MojoGrimoire.Soundness.ScalarCheck.scalarGettersCleanup MojoGrimoire.Soundness.ScalarCheck.scalarExprDrops MojoGrimoire.Soundness.ScalarCheck.scalarExprsDrops MojoGrimoire.Soundness.ScalarCheck.scalarExprModes
A place of fields contains no explicit destruction, so neither does an argument of the fragment, a forwarded struct, a field read or a construction included, nor a list of them such as the arguments of a call. Evaluating them leaves no getter cleanup to perform. Delaying the read, retaining an argument, or assigning directly to a destination preserves the outcome of validating an argument of the fragment.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.formTyReads MojoGrimoire.Soundness.ScalarCheck.operandTyReads
Looking at an operand’s form can establish a candidate type using the variables currently in scope. An undeclared variable can leave that type undetermined. Only successful validation establishes the expression’s type.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarEmptyList MojoGrimoire.Soundness.ScalarCheck.testOperand_none MojoGrimoire.Soundness.ScalarCheck.boolTest_free MojoGrimoire.Soundness.ScalarCheck.scalarOperandFit MojoGrimoire.Soundness.ScalarCheck.scalarHeldCopy MojoGrimoire.Soundness.ScalarCheck.scalarHeldLeft MojoGrimoire.Soundness.ScalarCheck.scalarKeepsBefore
Arguments of the fragment contain integer and Boolean literals, variables, field reads, reads of list elements, calls, constructions and operators. None is a list literal, so they have no literal elements to convert or copy. A call named like the test of a struct by its `__bool__`, `S.__bool__(e)`, when the program declares no struct `S`, has no struct test to validate: it is an ordinary call. That is so of every argument of the fragment.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBoolLhsMisfit MojoGrimoire.Soundness.ScalarCheck.scalarBoolRhsMisfit MojoGrimoire.Soundness.ScalarCheck.scalarReturnsRef MojoGrimoire.Soundness.ScalarCheck.scalarCopiedValue
Neither scalar operand can be a list literal that fails to initialize a Boolean. In a program of the fragment of struct parameters, no argument of the fragment has a result borrowed from a call. Determining whether a logical operator copies its operand preserves the state of local variables.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.candidateReads MojoGrimoire.Soundness.ScalarCheck.scalarLackingReads MojoGrimoire.Soundness.ScalarCheck.scalarLeftLacks
In a nested logical expression, operand forms determine whether a required truth conversion is missing. Finding that error does not consume any operand.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBeforeMisfit MojoGrimoire.Soundness.ScalarCheck.scalarOperandMisfit
The forms on either side of an operator can reveal a type mismatch before both operand types are known. This affects which error takes precedence and preserves the facts about the variables in scope.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarByRef MojoGrimoire.Soundness.ScalarCheck.scalarReadsSelf
Selecting a reference or value use of a scalar, including the receiver of an arithmetic operator, preserves the state of local variables.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.placeDrops_fields 7061762820803067860

MojoGrimoire.Soundness.ScalarCheck.scalarGetterCleanup 3997216048614285951

MojoGrimoire.Soundness.ScalarCheck.scalarGettersCleanup 5578093666043095742

MojoGrimoire.Soundness.ScalarCheck.scalarExprDrops 7533712508190924051

MojoGrimoire.Soundness.ScalarCheck.scalarExprsDrops 4538046585882426826

MojoGrimoire.Soundness.ScalarCheck.scalarExprModes 13144578431928139338

MojoGrimoire.Soundness.ScalarCheck.formTyReads 12393694356065998073

MojoGrimoire.Soundness.ScalarCheck.operandTyReads 16245666600447342674

MojoGrimoire.Soundness.ScalarCheck.scalarEmptyList 16235099304894201933

MojoGrimoire.Soundness.ScalarCheck.testOperand_none 15471094338468107830

MojoGrimoire.Soundness.ScalarCheck.boolTest_free 15912227271535498712

MojoGrimoire.Soundness.ScalarCheck.scalarOperandFit 7846217507871213684

MojoGrimoire.Soundness.ScalarCheck.scalarHeldCopy 18392110767635187620

MojoGrimoire.Soundness.ScalarCheck.scalarHeldLeft 15848820161207280077

MojoGrimoire.Soundness.ScalarCheck.scalarKeepsBefore 14526504964740642589

MojoGrimoire.Soundness.ScalarCheck.scalarBoolLhsMisfit 14263899642589782160

MojoGrimoire.Soundness.ScalarCheck.scalarBoolRhsMisfit 13991744502847562020

MojoGrimoire.Soundness.ScalarCheck.scalarReturnsRef 13040903168822589216

MojoGrimoire.Soundness.ScalarCheck.scalarCopiedValue 1266286039341807212

MojoGrimoire.Soundness.ScalarCheck.candidateReads 8400447620305487701

MojoGrimoire.Soundness.ScalarCheck.scalarLackingReads 16148488333953975254

MojoGrimoire.Soundness.ScalarCheck.scalarLeftLacks 7487895620605405130

MojoGrimoire.Soundness.ScalarCheck.scalarBeforeMisfit 8774958511807332619

MojoGrimoire.Soundness.ScalarCheck.scalarOperandMisfit 17903300602252630466

MojoGrimoire.Soundness.ScalarCheck.scalarByRef 780274037018459204

MojoGrimoire.Soundness.ScalarCheck.scalarReadsSelf 3116649960339212750
```
