import VersoManual
import MojoGrimoire.Soundness.ScalarWeaker
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Weakening scalar initialization facts" =>

:::moduleDocs
:::

When control-flow paths meet, the resulting frame may record less about a variable’s initialization than the path taken during execution.

:::readable MojoGrimoire.Soundness.ScalarVarWeaker MojoGrimoire.Soundness.ScalarWeaker
When control-flow paths join, a variable retains its name, type, and access. A definitely full or empty cell in the weaker description must have that property in the stronger one. Variables retain their binding order.
:::

:::readable MojoGrimoire.Soundness.ScalarCell.weaken MojoGrimoire.Soundness.StructCell.weaken MojoGrimoire.Soundness.ScalarWeaker.names MojoGrimoire.Soundness.ScalarWeaker.mem MojoGrimoire.Soundness.ScalarWeaker.aligned MojoGrimoire.Soundness.ScalarFrame.weaken
A weaker list of variables has the same names as the stronger one, and each of its variables is weaker than one of the stronger list; the two lists have the same names, types and access, in order, so the weaker keeps which cells are apart and where its references point. A cell, of a local or of a struct parameter, or a scalar frame satisfying the stronger initialization facts also satisfies the weaker ones in the same store and environment.
:::

```pins
MojoGrimoire.Soundness.ScalarVarWeaker 8433052365921691886

MojoGrimoire.Soundness.ScalarWeaker 11291145011226535731

MojoGrimoire.Soundness.ScalarCell.weaken 15912722109054046132

MojoGrimoire.Soundness.StructCell.weaken 11863564344540368000

MojoGrimoire.Soundness.ScalarWeaker.names 15629164430287656371

MojoGrimoire.Soundness.ScalarWeaker.mem 10092379588159961196

MojoGrimoire.Soundness.ScalarFrame.weaken 13529356131673491613

MojoGrimoire.Soundness.ScalarWeaker.aligned 2578785612555960123
```
