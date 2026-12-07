import VersoManual
import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar declarations" =>

:::moduleDocs (fingerprint := "10322930666751497024")
:::

A scalar declaration introduces a fresh local name. Any initializer is evaluated in the scope that precedes the declaration.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.bind_ok MojoGrimoire.Soundness.ScalarStmtCheck.scalar_visible MojoGrimoire.Soundness.ScalarStmtCheck.scalar_declarable (fingerprint := "18382358122777589894")
In sequential validation the state produced by one step is the input to the next. Both Int and Bool are visible types that may appear in a declaration.
:::

:::readable MojoGrimoire.Soundness.checkedScalarDecl (fingerprint := "7756828676872171641")
In a scope of `Int` and `Bool` variables with ordinary names, each owned, `read` or `mut`, a valid declaration has a fresh name. An initializer none of whose calls runs code of a struct has the declared type. The declaration prepends one local to the current scope and marks it initialized exactly when it supplies an initializer; the changes its initializer records are all else it changes.
:::
