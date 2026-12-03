import VersoManual
import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar declarations" =>

:::moduleDocs (fingerprint := "5624051721033918972")
:::

A scalar declaration introduces a fresh local name. Any initializer is evaluated in the scope that precedes the declaration.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.bind_ok MojoGrimoire.Soundness.ScalarStmtCheck.scalar_visible MojoGrimoire.Soundness.ScalarStmtCheck.scalar_declarable (fingerprint := "18382358122777589894")
In sequential validation the state produced by one step is the input to the next. Both Int and Bool are visible types that may appear in a declaration.
:::

:::readable MojoGrimoire.Soundness.checkedScalarDecl (fingerprint := "18208718092884619723")
A valid declaration has a fresh name. An initializer has the declared type. The declaration prepends one local to the current scope and marks it initialized exactly when it supplies an initializer.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.ownedScalars MojoGrimoire.Soundness.evalCheckedScalar (fingerprint := "9962700351358523761")
In a frame of owned scalar cells with ordinary source names, validating a scalar expression preserves the state. At every fuel and stack depth, evaluation returns a value of the assigned type or exhausts a resource budget.
:::
