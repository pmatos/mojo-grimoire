import VersoManual
import MojoGrimoire.Soundness.ScalarCheckState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source names in scalar frames" =>

:::moduleDocs
:::

A scalar scope records the names, types and access of its variables.

:::readable MojoGrimoire.Soundness.ScalarVars MojoGrimoire.Soundness.ScalarVars.noTemps MojoGrimoire.Soundness.ScalarVars.push MojoGrimoire.Soundness.ScalarVars.declare
In the scope of a function with given list variables and struct parameters, the variables are distinctly named and are the variables of such a function: each owned, `read` or `mut`, and each an `Int` or a `Bool`, a list of either when the list variables name it, or a `read` struct when the struct parameters name it. A scope extended by a fresh source declaration, under no struct parameter's name, of a scalar that is no list variable or of a list of scalars that is one, is such a scope. Ordinary source names are disjoint from the names reserved for temporary cells.
:::

:::readable MojoGrimoire.Soundness.ScalarVars.ofLayout MojoGrimoire.Soundness.ScalarVars.drop
Changing initialization metadata preserves the access, names and types of a scope with the same layout. Discarding a prefix of local bindings also retains these source-frame properties.
:::

```pins
MojoGrimoire.Soundness.ScalarVars 2466743034405707025

MojoGrimoire.Soundness.ScalarVars.noTemps 6933627813026553501

MojoGrimoire.Soundness.ScalarVars.push 16260569866468860015

MojoGrimoire.Soundness.ScalarVars.declare 13546601313439005228

MojoGrimoire.Soundness.ScalarVars.ofLayout 13343218841127767412

MojoGrimoire.Soundness.ScalarVars.drop 8206710911710146455
```
