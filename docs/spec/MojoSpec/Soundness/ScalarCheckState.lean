import VersoManual
import MojoGrimoire.Soundness.ScalarCheckState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source names in scalar frames" =>

:::moduleDocs (fingerprint := "15231761703750310086")
:::

:::readable MojoGrimoire.Soundness.ScalarVars MojoGrimoire.Soundness.ScalarVars.nil MojoGrimoire.Soundness.ScalarVars.noTemps MojoGrimoire.Soundness.ScalarVars.declare (fingerprint := "16763464190902200624")
An empty function scope and a scope extended by a fresh source declaration contain distinctly named owned scalar variables. Ordinary source names exclude the temporary-cell path in the expression checker.
:::

:::readable MojoGrimoire.Soundness.ScalarVars.ofLayout MojoGrimoire.Soundness.ScalarVars.drop (fingerprint := "10530784913092700473")
Changing initialization metadata preserves the ownership, names and types of a scope with the same layout. Discarding a prefix of local bindings also retains these source-frame properties.
:::
