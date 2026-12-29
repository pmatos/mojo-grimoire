import VersoManual
import MojoGrimoire.Elab.BlockStores
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Deaths at a store" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockPlan.kept MojoGrimoire.Elab.BlockPlan.kept_eq MojoGrimoire.Elab.BlockPlan.groups MojoGrimoire.Elab.BlockPlan.groups_eq MojoGrimoire.Elab.BlockPlan.release MojoGrimoire.Elab.BlockPlan.release_eq
*Definition.* A returned reference may keep owned slots until
the store reads it. Select the outermost dying slots first, then
divide them into groups according to what must stay live. Each
group follows destruction order, retaining every owned occurrence
and any test for a value still present.
:::

:::readable MojoGrimoire.Elab.BlockPlan.ending MojoGrimoire.Elab.BlockPlan.ending_eq MojoGrimoire.Elab.BlockPlan.Input.update MojoGrimoire.Elab.BlockPlan.Input.Correct.update_eq MojoGrimoire.Elab.BlockPlan.before MojoGrimoire.Elab.BlockPlan.before_eq (pin := MojoGrimoire.Elab.dying) (pin := MojoGrimoire.Elab.oldKept)
*Theorem.* Among the slots used by a statement, leave out each
slot moved away and each slot already destroyed or consumed.
Leave out the proper parts of a destroyed or consumed slot too.
Add the slots defined by the statement, even when their old
values died inside it. Removing the slots still live afterwards
gives the deaths at that statement.

To evaluate the right-hand side, start with the slots live after
the store, remove the slots it defines and add the places it needs.
Keep any old values that must survive a possible error. Among the
owned slots the right-hand side uses, exclude moves, earlier releases
and slots still live when selecting candidates for destruction
before the store.
:::

:::readable MojoGrimoire.Elab.BlockPlan.splitVariable MojoGrimoire.Elab.BlockPlan.splitVariable_eq (pin := MojoGrimoire.Elab.BlockPlan.store)
*Theorem.* A store through a reference selects all candidates for
release before the store if its target shares a slot with a direct
read or a possible origin of the result, or if the top operation
may raise and the result points into no slot. Otherwise there is
no split. From the selected list, omit any part whose enclosing
slot also dies at the statement.
:::

:::readable MojoGrimoire.Elab.BlockPlan.store MojoGrimoire.Elab.BlockPlan.union_empty MojoGrimoire.Elab.BlockPlan.empty_union MojoGrimoire.Elab.BlockPlan.diff_empty MojoGrimoire.Elab.BlockPlan.store_no_parts MojoGrimoire.Elab.BlockPlan.store_eq
*Theorem.* With no assigned parts, storing into a variable leaves
no proper part to retain and has no index to write back. This
also holds through a reference variable. The old value still
survives where a copy, an overlapping read or a possible error
requires it. The explicit store and its releases agree in full.
:::

```pins
MojoGrimoire.Elab.BlockPlan.kept 379147374488429762

MojoGrimoire.Elab.BlockPlan.kept_eq 16469861602264471543

MojoGrimoire.Elab.BlockPlan.groups 459314196687071467

MojoGrimoire.Elab.BlockPlan.groups_eq 3835990651381554074

MojoGrimoire.Elab.BlockPlan.release 15288878216811525489

MojoGrimoire.Elab.BlockPlan.release_eq 4011580536479479732

MojoGrimoire.Elab.BlockPlan.ending 11552150845777761811

MojoGrimoire.Elab.BlockPlan.ending_eq 16895937106176641139

MojoGrimoire.Elab.BlockPlan.Input.update 12159092014175414430

MojoGrimoire.Elab.BlockPlan.Input.Correct.update_eq 6041070229572024200

MojoGrimoire.Elab.BlockPlan.before 5011472488050481327

MojoGrimoire.Elab.BlockPlan.before_eq 4964669072608721357

MojoGrimoire.Elab.BlockPlan.store 18194355223980290945

MojoGrimoire.Elab.BlockPlan.union_empty 8381934923892782559

MojoGrimoire.Elab.BlockPlan.empty_union 7573086662770297849

MojoGrimoire.Elab.BlockPlan.diff_empty 6786705371078956701

MojoGrimoire.Elab.BlockPlan.store_no_parts 13181254059118154916

MojoGrimoire.Elab.BlockPlan.store_eq 6572769655647408099

MojoGrimoire.Elab.dying 9183451138066808978

MojoGrimoire.Elab.oldKept 12232253906782848437

MojoGrimoire.Elab.BlockPlan.splitVariable 12796221915118605388

MojoGrimoire.Elab.BlockPlan.splitVariable_eq 12432681235118723642
```
