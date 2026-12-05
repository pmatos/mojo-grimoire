import VersoManual
import MojoGrimoire.Soundness.ScalarStmtExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expressions in statements" =>

:::moduleDocs (fingerprint := "7399080413349874901")
:::

The same scalar expression can be valid in one statement and invalid in another. An integer can be printed or stored in an Int variable. A condition must produce a Boolean.

:::readable MojoGrimoire.Soundness.ScalarCheck.expectScalar (fingerprint := "1591105472976058458")
A value of type `None`, `Int` or `Bool` fits a required type only if the two types agree.
:::

:::readable MojoGrimoire.Soundness.checkedScalarCond (fingerprint := "12868006872327153913")
In a program of scalar functions and a scope of owned scalars, in either phase of validation, whether or not it is reachable, the condition of a valid `if` or `while` has type Bool. A truth conversion subject to the constant-folding restriction must also satisfy that restriction. Validating the condition preserves the local state.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrintArg (fingerprint := "14250838689650650665")
In a statement, in either phase of validation, whether or not it is reachable, each valid scalar argument to `print` has type Int or Bool: a call that gives back `None` cannot be printed. Reading a variable directly, or using another scalar expression by reference, preserves the local bindings.
:::

:::readable MojoGrimoire.Soundness.checkedScalarInitValue (fingerprint := "11788140618783977136")
A valid initializer in a scalar declaration, in either phase of validation, whether or not it is reachable, has the declared type of its destination; only a `return` in a function returning `None` accepts a call that gives back `None`. Validating that initializer, including its implicit copy requirements, preserves the state of local variables.
:::
