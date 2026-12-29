import VersoManual
import MojoGrimoire.Elab.IndexedBlock
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ownership and liveness through a block" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockPlan.realize MojoGrimoire.Elab.BlockPlan.Agrees.realize_eq MojoGrimoire.Elab.BlockPlan.save MojoGrimoire.Elab.BlockPlan.save_eq MojoGrimoire.Elab.BlockPlan.flat MojoGrimoire.Elab.BlockPlan.flat_eq
*Definition.* At a block boundary the ordered list of live
slots can be read in full. An ordinary step can start a fresh
sequence of layers, in particular when assigned parts can keep
a value live.
:::

:::readable MojoGrimoire.Elab.BlockPlan.stmt MojoGrimoire.Elab.BlockPlan.block MojoGrimoire.Elab.BlockPlan.stmt_eq MojoGrimoire.Elab.BlockPlan.block_eq
*Theorem.* Each statement inherits the order of owned slots
from its predecessors and the live slots from its continuation.
A test supplies each arm or loop body with its own continuation.
A protected body or cleanup retains every way out. Both the
explicit statements and the ordered list of slots live on entry
agree with the ordinary pass.
:::

:::readable MojoGrimoire.Elab.BlockPlan.prepared MojoGrimoire.Elab.BlockPlan.prepared_eq MojoGrimoire.Elab.BlockPlan.run MojoGrimoire.Elab.BlockPlan.run_eq
*Theorem.* Starting with all the owned occurrences in their
given order, resolving each name by its first binding in scope,
and reading the entry slots at the end preserves the
entire result for every block and every continuation. This holds
whether the bindings are shared with the liveness summaries or
taken afresh on entry.
:::

```pins
MojoGrimoire.Elab.BlockPlan.realize 5547294014202702302

MojoGrimoire.Elab.BlockPlan.Agrees.realize_eq 8598676929857991003

MojoGrimoire.Elab.BlockPlan.save 1441157007814002108

MojoGrimoire.Elab.BlockPlan.save_eq 6086091784025014008

MojoGrimoire.Elab.BlockPlan.flat 15906775623394722160

MojoGrimoire.Elab.BlockPlan.flat_eq 17998937156387996760

MojoGrimoire.Elab.BlockPlan.stmt 15263427707499107391

MojoGrimoire.Elab.BlockPlan.block 14085182229749252154

MojoGrimoire.Elab.BlockPlan.stmt_eq 3480059717816761584

MojoGrimoire.Elab.BlockPlan.block_eq 14343422723344284792

MojoGrimoire.Elab.BlockPlan.run 15929825671370303481

MojoGrimoire.Elab.BlockPlan.run_eq 10960358216160133695

MojoGrimoire.Elab.BlockPlan.prepared 6734492418890014982

MojoGrimoire.Elab.BlockPlan.prepared_eq 9595595973967561835
```
