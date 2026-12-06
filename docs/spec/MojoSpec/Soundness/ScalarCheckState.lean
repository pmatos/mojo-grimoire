import VersoManual
import MojoGrimoire.Soundness.ScalarCheckState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source names in scalar frames" =>

:::moduleDocs (fingerprint := "5177795316702649989")
:::

A scalar scope records the names, types and access of its variables.

:::readable MojoGrimoire.Soundness.ScalarVars MojoGrimoire.Soundness.ScalarVars.noTemps MojoGrimoire.Soundness.ScalarVars.declare (fingerprint := "3085860125488226355")
In a scalar scope, the variables are distinctly named `Int` and `Bool` variables, each owned, `read` or `mut`. A scope extended by a fresh source declaration is a scalar scope. Ordinary source names are disjoint from the names reserved for temporary cells.
:::

:::readable MojoGrimoire.Soundness.ScalarVars.ofLayout MojoGrimoire.Soundness.ScalarVars.drop (fingerprint := "10530784913092700473")
Changing initialization metadata preserves the access, names and types of a scope with the same layout. Discarding a prefix of local bindings also retains these source-frame properties.
:::
