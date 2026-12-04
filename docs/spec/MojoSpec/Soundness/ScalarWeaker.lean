import VersoManual
import MojoGrimoire.Soundness.ScalarWeaker
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Weakening scalar initialization facts" =>

:::moduleDocs (fingerprint := "3868864265861921727")
:::

When control-flow paths meet, the resulting frame may record less about a variable’s initialization than the path taken during execution.

:::readable MojoGrimoire.Soundness.ScalarVarWeaker MojoGrimoire.Soundness.ScalarWeaker (fingerprint := "13367135022501718630")
When control-flow paths join, a variable retains its name, type, and access. A definitely full or empty cell in the weaker description must have that property in the stronger one. Variables retain their binding order.
:::

:::readable MojoGrimoire.Soundness.ScalarCell.weaken MojoGrimoire.Soundness.ScalarWeaker.names MojoGrimoire.Soundness.ScalarFrame.weaken (fingerprint := "2933611273017108642")
A cell or scalar frame satisfying the stronger initialization facts also satisfies the weaker ones in the same store and environment.
:::
