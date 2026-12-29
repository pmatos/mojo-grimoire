import VersoManual
import MojoGrimoire.Elab.BlockEdges
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ordered deaths on control edges" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockPlan.edge MojoGrimoire.Elab.BlockPlan.edge_eq MojoGrimoire.Elab.BlockPlan.test MojoGrimoire.Elab.BlockPlan.test_eq
*Theorem.* Among the slots dying on an edge, those read for the
last time by the test come first. Selecting the dying occurrences
before making this partition preserves both groups in order.
The test itself has the same uses, transfers and releases.
:::

:::readable MojoGrimoire.Elab.BlockPlan.loop MojoGrimoire.Elab.BlockPlan.loop_eq
*Theorem.* At a loop, remove the condition's temporary slots
from the head and give the body its own destinations for leaving
and continuing. Read any reference result before destroying
what dies on the edge into the body or on leaving the loop.
:::

:::readable MojoGrimoire.Elab.BlockPlan.branch MojoGrimoire.Elab.BlockPlan.branch_eq
*Theorem.* When each arm has one continuation, its entry slots
and the places the condition still needs determine the releases
on each edge. A failed case leaves its releases to the way out
of that case. These choices give the same explicit branch.
:::

```pins
MojoGrimoire.Elab.BlockPlan.edge 17523153865466438243

MojoGrimoire.Elab.BlockPlan.edge_eq 13305003272040977245

MojoGrimoire.Elab.BlockPlan.test 35864615686029602

MojoGrimoire.Elab.BlockPlan.test_eq 12805980950965653335

MojoGrimoire.Elab.BlockPlan.loop 2958311662425250400

MojoGrimoire.Elab.BlockPlan.loop_eq 4519985677812049348

MojoGrimoire.Elab.BlockPlan.branch 11856709807085941232

MojoGrimoire.Elab.BlockPlan.branch_eq 18236758177711948103
```
