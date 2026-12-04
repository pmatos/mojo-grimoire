import VersoManual
import MojoGrimoire.Soundness.ScalarStmtExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expressions in statements" =>

:::moduleDocs (fingerprint := "9039704026075635769")
:::

The same scalar expression can be valid in one statement and invalid in another. An integer can be printed or stored in an Int variable. A condition must produce a Boolean.

:::readable MojoGrimoire.Soundness.ScalarCheck.expectScalar MojoGrimoire.Soundness.ScalarCheck.copyLastReads (fingerprint := "9826962402167492848")
A scalar fits a required type only if the two types agree. When an implicit copy is invalid, another operand error may take precedence. The expression is still rejected.
:::

:::readable MojoGrimoire.Soundness.checkedScalarCond (fingerprint := "2077158974050595960")
In a scope of owned scalars, in either phase of validation, whether or not it is reachable, the condition of a valid `if` or `while` has type Bool. A truth conversion subject to the constant-folding restriction must also satisfy that restriction. Validating the condition preserves the local state.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrintArg (fingerprint := "16942075800367214666")
In a statement, in either phase of validation, whether or not it is reachable, each valid scalar argument to `print` has type Int or Bool. Reading a variable directly, or using another scalar expression by reference, preserves the local bindings.
:::

:::readable MojoGrimoire.Soundness.checkedScalarInitValue (fingerprint := "3803668169992685868")
A valid initializer in a scalar declaration, in either phase of validation, whether or not it is reachable, has the declared type of its destination. Validating that initializer, including its implicit copy requirements, preserves the state of local variables.
:::
