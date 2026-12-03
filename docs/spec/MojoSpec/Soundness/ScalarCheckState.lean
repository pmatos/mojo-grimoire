import VersoManual
import MojoGrimoire.Soundness.ScalarCheckState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source names in scalar frames" =>

:::moduleDocs (fingerprint := "15231761703750310086")
:::

A scalar scope records the names, types and ownership of its local variables.

:::readable MojoGrimoire.Soundness.ScalarVars MojoGrimoire.Soundness.ScalarVars.nil MojoGrimoire.Soundness.ScalarVars.noTemps MojoGrimoire.Soundness.ScalarVars.declare (fingerprint := "16763464190902200624")
An empty scope and a scope extended by a fresh source declaration have distinctly named, owned scalar variables. Ordinary source names are disjoint from the names reserved for temporary cells.
:::

:::readable MojoGrimoire.Soundness.ScalarVars.ofLayout MojoGrimoire.Soundness.ScalarVars.drop (fingerprint := "10530784913092700473")
Changing initialization metadata preserves the ownership, names and types of a scope with the same layout. Discarding a prefix of local bindings also retains these source-frame properties.
:::
