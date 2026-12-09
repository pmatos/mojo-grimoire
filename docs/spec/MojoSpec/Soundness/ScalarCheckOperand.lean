import VersoManual
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types and uses of scalar operands" =>

:::moduleDocs (fingerprint := "12809768576670573036")
:::

An operator can use the form of an operand to select a typing rule. An integer literal, a variable and a nested expression can supply different information before the whole expression has a type.

:::readable MojoGrimoire.Soundness.ScalarCheck.placeDrops_fields MojoGrimoire.Soundness.ScalarCheck.scalarGetterCleanup MojoGrimoire.Soundness.ScalarCheck.scalarGettersCleanup MojoGrimoire.Soundness.ScalarCheck.scalarExprDrops MojoGrimoire.Soundness.ScalarCheck.scalarExprsDrops MojoGrimoire.Soundness.ScalarCheck.scalarExprModes (fingerprint := "12755899793864824810")
A place of fields contains no explicit destruction, so neither does an argument of the fragment, a field read or a construction included, nor a list of them such as the arguments of a call. Evaluating them leaves no getter cleanup to perform. Delaying the read, retaining an argument, or assigning directly to a destination preserves the outcome of validating an argument of the fragment.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.formTyReads MojoGrimoire.Soundness.ScalarCheck.operandTyReads (fingerprint := "7610023666094637444")
Looking at an operand’s form can establish a candidate type using the variables currently in scope. An undeclared variable can leave that type undetermined. Only successful validation establishes the expression’s type.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarEmptyList MojoGrimoire.Soundness.ScalarCheck.testOperand_none MojoGrimoire.Soundness.ScalarCheck.boolTest_free MojoGrimoire.Soundness.ScalarCheck.scalarOperandFit MojoGrimoire.Soundness.ScalarCheck.scalarHeldCopy MojoGrimoire.Soundness.ScalarCheck.scalarHeldLeft MojoGrimoire.Soundness.ScalarCheck.scalarKeepsBefore (fingerprint := "4493548551408828496")
Arguments of the fragment contain integer and Boolean literals, variables, field reads, reads of list elements, calls, constructions and operators. None is a list literal, so they have no literal elements to convert or copy. A call named like the test of a struct by its `__bool__`, `S.__bool__(e)`, when the program declares no struct `S`, has no struct test to validate: it is an ordinary call. That is so of every argument of the fragment.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBoolRhsMisfit MojoGrimoire.Soundness.ScalarCheck.scalarReturnsRef MojoGrimoire.Soundness.ScalarCheck.scalarCopiedValue (fingerprint := "10936558272942713812")
A scalar right operand cannot produce the diagnostic for a Boolean compared with a list literal. In a program of the fragment of struct parameters, no argument of the fragment has a result borrowed from a call. Determining whether a logical operator copies its operand preserves the state of local variables.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.candidateReads MojoGrimoire.Soundness.ScalarCheck.scalarLackingReads MojoGrimoire.Soundness.ScalarCheck.scalarLeftLacks (fingerprint := "5397683904658098477")
In a nested logical expression, operand forms determine whether a required truth conversion is missing. Finding that error does not consume any operand.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarBeforeMisfit MojoGrimoire.Soundness.ScalarCheck.scalarOperandMisfit (fingerprint := "17237634956546869358")
The forms on either side of an operator can reveal a type mismatch before both operand types are known. This affects which error takes precedence and preserves the facts about the variables in scope.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarByRef MojoGrimoire.Soundness.ScalarCheck.scalarReadsSelf (fingerprint := "12137658511945154937")
Selecting a reference or value use of a scalar, including the receiver of an arithmetic operator, preserves the state of local variables.
:::
