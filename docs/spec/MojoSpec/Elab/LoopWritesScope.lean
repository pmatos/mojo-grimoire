import VersoManual
import MojoGrimoire.Elab.LoopWritesScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LoopWritesScope`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What an endless loop assigns, in two scopes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.pathWrites_scope MojoGrimoire.Elab.pathWritesBlock_scope MojoGrimoire.Elab.loopWrites_scope MojoGrimoire.Elab.caseWrites_scope
*Theorem.* Two scopes in which every assignment outside $`x` assigns the same
places give the same places for a block that assigns no part of $`x`.
:::

:::readable MojoGrimoire.Elab.pathWrites_mask MojoGrimoire.Elab.pathWritesBlock_mask MojoGrimoire.Elab.loopWrites_mask MojoGrimoire.Elab.caseWrites_mask MojoGrimoire.Elab.maskAgrees MojoGrimoire.Elab.maskAgrees_union MojoGrimoire.Elab.maskAgrees_getD MojoGrimoire.Elab.maskAgrees_bothWays
*Theorem.* Whether every path assigns one place depends only on which
assignments assign that place.
:::

```pins
MojoGrimoire.Elab.caseWrites_scope 7579577235168211903

MojoGrimoire.Elab.caseWrites_mask 17162566863917833455

MojoGrimoire.Elab.maskAgrees 9929146387111821132

MojoGrimoire.Elab.maskAgrees_union 120469057699050625

MojoGrimoire.Elab.maskAgrees_getD 16364742452919501380

MojoGrimoire.Elab.maskAgrees_bothWays 10054110644160908989

MojoGrimoire.Elab.pathWrites_scope 4302341019060683649

MojoGrimoire.Elab.pathWritesBlock_scope 12533781766541079012

MojoGrimoire.Elab.loopWrites_scope 8777384716932823614

MojoGrimoire.Elab.pathWrites_mask 16911946232887428050

MojoGrimoire.Elab.pathWritesBlock_mask 17174858262464769448

MojoGrimoire.Elab.loopWrites_mask 2428838272755972569
```
