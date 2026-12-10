import VersoManual
import MojoGrimoire.Soundness.ScalarCheckState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source names in scalar frames" =>

:::moduleDocs
:::

A scalar scope records the names, types and access of its variables.

:::readable MojoGrimoire.Soundness.ScalarVars MojoGrimoire.Soundness.ScalarVars.noTemps MojoGrimoire.Soundness.ScalarVars.cons MojoGrimoire.Soundness.ScalarVars.push MojoGrimoire.Soundness.ScalarVars.declare
In the scope of a function with given list variables, reference names and struct parameters, the variables are distinctly named and are the variables of such a function: each a reference of the function, or owned, `read` or `mut`, and an `Int` or a `Bool`, a list of either when the list variables name it, or a `read` struct when the struct parameters name it. A scope extended by a fresh variable of an ordinary name of either kind is such a scope. So is a scope extended by a fresh source declaration, under neither a struct parameter's name nor a reference name, of a scalar that is no list variable or of a list of scalars that is one. Ordinary source names are disjoint from the names reserved for temporary cells.
:::

:::readable MojoGrimoire.Soundness.ScalarVars.ofLayout MojoGrimoire.Soundness.ScalarVars.drop
Changing initialization metadata preserves the access, names and types of a scope with the same layout. Discarding a prefix of local bindings also retains these source-frame properties.
:::

```pins
MojoGrimoire.Soundness.ScalarVars 11946284871148764197

MojoGrimoire.Soundness.ScalarVars.noTemps 174482334214164806

MojoGrimoire.Soundness.ScalarVars.cons 13702459517585823731

MojoGrimoire.Soundness.ScalarVars.push 18256662741216891187

MojoGrimoire.Soundness.ScalarVars.declare 13327858607300431581

MojoGrimoire.Soundness.ScalarVars.ofLayout 11802064911878410302

MojoGrimoire.Soundness.ScalarVars.drop 6685896451959109972
```
