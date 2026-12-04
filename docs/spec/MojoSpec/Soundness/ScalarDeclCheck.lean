import VersoManual
import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar declarations" =>

:::moduleDocs (fingerprint := "6560312417964523302")
:::

A reachable scalar declaration introduces a fresh local name. Any initializer is evaluated in the scope that precedes the declaration.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.scalar_declarable (fingerprint := "48682754282795390")
Both Int and Bool are types that may appear in a declaration.
:::

:::readable MojoGrimoire.Soundness.checkedScalarDecl (fingerprint := "15798474939659996431")
A valid declaration has a fresh name. An initializer has the declared type. The declaration prepends one local to the current scope and marks it initialized exactly when it supplies an initializer.
:::
