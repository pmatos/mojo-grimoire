import VersoManual
import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar declarations" =>

:::moduleDocs
:::

A scalar declaration introduces a fresh local name. Any initializer is evaluated in the scope that precedes the declaration.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.bind_ok MojoGrimoire.Soundness.ScalarStmtCheck.scalar_visible MojoGrimoire.Soundness.ScalarStmtCheck.scalar_declarable
In sequential validation the state produced by one step is the input to the next. Both Int and Bool are visible types that may appear in a declaration.
:::

:::readable MojoGrimoire.Soundness.checkedDecl
A valid declaration of a name other than `_`, of a visible type that may be declared, has a fresh name, whatever the type. When validating its initializer, if any, reads the state, the declaration prepends one local to the current scope, initialized exactly when there is an initializer; the changes the initializer records are all else it changes.
:::

:::readable MojoGrimoire.Soundness.checkedScalarDecl
In a scope of variables with ordinary names, each a reference of the function or owned, `read` or `mut`, each an `Int` or a `Bool`, a list of either when the function's list variables name it, or a struct when it is one of the function's struct parameters, which are `read`, a valid declaration of a name other than `_` has a fresh name. An initializer that is an expression of the fragment and uses list variables and references only where the fragment allows has the declared type. The declaration prepends one local to the current scope and marks it initialized exactly when it supplies an initializer; the changes its initializer records are all else it changes.
:::

```pins
MojoGrimoire.Soundness.ScalarStmtCheck.bind_ok 15284899605021883262

MojoGrimoire.Soundness.ScalarStmtCheck.scalar_visible 804228870310479718

MojoGrimoire.Soundness.ScalarStmtCheck.scalar_declarable 48682754282795390

MojoGrimoire.Soundness.checkedDecl 7327157755874995384

MojoGrimoire.Soundness.checkedScalarDecl 10112399503929209013
```
