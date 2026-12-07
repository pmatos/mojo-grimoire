import VersoManual
import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar declarations" =>

:::moduleDocs (fingerprint := "18160898744232129208")
:::

A scalar declaration introduces a fresh local name. Any initializer is evaluated in the scope that precedes the declaration.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.bind_ok MojoGrimoire.Soundness.ScalarStmtCheck.scalar_visible MojoGrimoire.Soundness.ScalarStmtCheck.scalar_declarable (fingerprint := "18382358122777589894")
In sequential validation the state produced by one step is the input to the next. Both Int and Bool are visible types that may appear in a declaration.
:::

:::readable MojoGrimoire.Soundness.checkedDecl (fingerprint := "13481621542191811530")
A valid declaration of a visible type that may be declared has a fresh name, whatever the type. When validating its initializer, if any, reads the state, the declaration prepends one local to the current scope, initialized exactly when there is an initializer; the changes the initializer records are all else it changes.
:::

:::readable MojoGrimoire.Soundness.checkedScalarDecl (fingerprint := "7840254294278168304")
In a scope of variables with ordinary names, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, a valid declaration has a fresh name. An initializer none of whose calls runs code of a struct and that avoids the list variables has the declared type. The declaration prepends one local to the current scope and marks it initialized exactly when it supplies an initializer; the changes its initializer records are all else it changes.
:::
