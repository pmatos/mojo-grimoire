import VersoManual
import MojoGrimoire.Soundness.ScalarStmtExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expressions in statements" =>

:::moduleDocs
:::

The same scalar expression can be valid in one statement and invalid in another. An integer can be printed or stored in an Int variable. A condition must produce a Boolean.

:::readable MojoGrimoire.Soundness.checkedScalarCond
In a program of the fragment of struct parameters and a scope of variables with ordinary names, each a reference of the function or owned, `read` or `mut`, each an `Int` or a `Bool`, a list of either when the function's list variables name it, or a struct when it is one of the function's struct parameters, which are `read`, for an expression that uses list variables and references only where the fragment allows, in either phase of validation, whether or not it is reachable, the condition of a valid `if` or `while` that is an expression of the fragment has type Bool. The same holds of the expressions below. A truth conversion subject to the constant-folding restriction must also satisfy that restriction. Validating the condition preserves the local state but the changes it records.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrintArg
In the same program and scope, in a statement, in either phase of validation, whether or not it is reachable, each valid scalar argument to `print` has type Int or Bool: a call that gives back `None` cannot be printed. Reading a variable or a field directly, or using another scalar expression by reference, preserves the local bindings.
:::

:::readable MojoGrimoire.Soundness.checkedScalarInitValue
In the same program and scope, a valid initializer in a scalar declaration, in either phase of validation, whether or not it is reachable, has the declared type of its destination, so an `Int` or `Bool` initializer rejects a call that gives back `None`. Validating that initializer, including its implicit copy requirements, preserves the state of local variables, whether it is read by value or, as in a typed discard, by reference.
:::

```pins
MojoGrimoire.Soundness.checkedScalarCond 4605485448860553314

MojoGrimoire.Soundness.checkedScalarPrintArg 13964910684079168611

MojoGrimoire.Soundness.checkedScalarInitValue 5556482707399261476
```
