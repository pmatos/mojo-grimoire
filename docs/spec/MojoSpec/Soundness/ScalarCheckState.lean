import VersoManual
import MojoGrimoire.Soundness.ScalarCheckState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source names in scalar frames" =>

:::moduleDocs (fingerprint := "4712423780467278464")
:::

A scalar scope records the names, types and access of its variables.

:::readable MojoGrimoire.Soundness.ScalarVars MojoGrimoire.Soundness.ScalarVars.noTemps MojoGrimoire.Soundness.ScalarVars.push MojoGrimoire.Soundness.ScalarVars.declare (fingerprint := "12957011718090628206")
In the scope of a function with given list variables, the variables are distinctly named, each owned, `read` or `mut`, and each an `Int` or a `Bool` unless the list variables name it, and then a list of either. A scope extended by a fresh source declaration, of a scalar that is no list variable or of a list of scalars that is one, is such a scope. Ordinary source names are disjoint from the names reserved for temporary cells.
:::

:::readable MojoGrimoire.Soundness.ScalarVars.ofLayout MojoGrimoire.Soundness.ScalarVars.drop (fingerprint := "1860290048297811529")
Changing initialization metadata preserves the access, names and types of a scope with the same layout. Discarding a prefix of local bindings also retains these source-frame properties.
:::
