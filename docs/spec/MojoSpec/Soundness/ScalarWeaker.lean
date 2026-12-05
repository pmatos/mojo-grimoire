import VersoManual
import MojoGrimoire.Soundness.ScalarWeaker
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Weakening scalar initialization facts" =>

:::moduleDocs (fingerprint := "2452357020349901624")
:::

When control-flow paths meet, the resulting frame may record less about a variable’s initialization than the path taken during execution.

:::readable MojoGrimoire.Soundness.ScalarVarWeaker MojoGrimoire.Soundness.ScalarWeaker (fingerprint := "13367135022501718630")
When control-flow paths join, a variable retains its name, type, and access. A definitely full or empty cell in the weaker description must have that property in the stronger one. Variables retain their binding order.
:::

:::readable MojoGrimoire.Soundness.ScalarCell.weaken MojoGrimoire.Soundness.ScalarWeaker.names MojoGrimoire.Soundness.ScalarWeaker.mem MojoGrimoire.Soundness.ScalarFrame.weaken (fingerprint := "17830147025307538649")
A weaker list of variables has the same names as the stronger one, and each of its variables is weaker than one of the stronger list. A cell or scalar frame satisfying the stronger initialization facts also satisfies the weaker ones in the same store and environment.
:::
