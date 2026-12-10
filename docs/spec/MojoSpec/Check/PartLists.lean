import VersoManual
import MojoGrimoire.Check.PartLists
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.PartLists`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Lists of parts: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Apart MojoGrimoire.Check.isPrefixOf_eq_false_iff MojoGrimoire.Check.mem_union MojoGrimoire.Check.initialized_eq_false_iff
Two parts are apart when neither is at or above the other. A part is in the union of two lists when it is in either. A part is not initialized when an uninitialized part is at or above it, or below it.
:::

:::readable MojoGrimoire.Check.mem_uninitialize MojoGrimoire.Check.prefix_uninitialize
Marking a part uninitialized adds at most that part to the list. The parts at or above a given part are then the earlier ones, or the marked part when it is at or above it.
:::

:::readable MojoGrimoire.Check.prefix_join MojoGrimoire.Check.mem_joinUninit MojoGrimoire.Check.joinUninit_covers_left MojoGrimoire.Check.joinUninit_covers_right
After a join of two lists, a part has a part at or above it exactly when it has one in either list; each part of the join comes from one of them, and each part of either list has a part of the join at or above it.
:::

:::readable MojoGrimoire.Check.uninitialize_apart MojoGrimoire.Check.joinUninit_apart MojoGrimoire.Check.apart_split
Marking a part uninitialized and joining lists keep the parts of a list apart. Two parts apart from each other share a common part above them, below which they take different fields.
:::

```pins
MojoGrimoire.Check.Apart 11608411378317424571

MojoGrimoire.Check.isPrefixOf_eq_false_iff 16578496097492674468

MojoGrimoire.Check.mem_union 5160529225021850836

MojoGrimoire.Check.initialized_eq_false_iff 12614126064021426677

MojoGrimoire.Check.mem_uninitialize 14786146194330299509

MojoGrimoire.Check.prefix_uninitialize 3376503186152502794

MojoGrimoire.Check.prefix_join 3526566908795265712

MojoGrimoire.Check.mem_joinUninit 11447953250229450531

MojoGrimoire.Check.joinUninit_covers_left 12078649606452394411

MojoGrimoire.Check.joinUninit_covers_right 17121204902708007745

MojoGrimoire.Check.uninitialize_apart 13582059449115176334

MojoGrimoire.Check.joinUninit_apart 9387681441777245182

MojoGrimoire.Check.apart_split 3564751451843215856
```
