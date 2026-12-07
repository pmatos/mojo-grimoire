import VersoManual
import MojoGrimoire.Soundness.ScalarStmtExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expressions in statements" =>

:::moduleDocs (fingerprint := "12020571296038433921")
:::

The same scalar expression can be valid in one statement and invalid in another. An integer can be printed or stored in an Int variable. A condition must produce a Boolean.

:::readable MojoGrimoire.Soundness.checkedScalarCond (fingerprint := "7135677437853934397")
In a program of the fragment of list locals and a scope of variables with ordinary names, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, for an expression that avoids the list variables, in either phase of validation, whether or not it is reachable, the condition of a valid `if` or `while` none of whose calls runs code of a struct has type Bool. The same holds of the expressions below. A truth conversion subject to the constant-folding restriction must also satisfy that restriction. Validating the condition preserves the local state but the changes it records.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrintArg (fingerprint := "5578618095324042091")
In the same program and scope, in a statement, in either phase of validation, whether or not it is reachable, each valid scalar argument to `print` has type Int or Bool: a call that gives back `None` cannot be printed. Reading a variable directly, or using another scalar expression by reference, preserves the local bindings.
:::

:::readable MojoGrimoire.Soundness.checkedScalarInitValue (fingerprint := "16244820789406856103")
In the same program and scope, a valid initializer in a scalar declaration, in either phase of validation, whether or not it is reachable, has the declared type of its destination, so an `Int` or `Bool` initializer rejects a call that gives back `None`. Validating that initializer, including its implicit copy requirements, preserves the state of local variables.
:::
