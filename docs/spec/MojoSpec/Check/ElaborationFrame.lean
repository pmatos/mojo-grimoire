import VersoManual
import MojoGrimoire.Check.ElaborationFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checker state after a destruction" =>

:::moduleDocs (fingerprint := "18289434444787234026")
:::

:::readable MojoGrimoire.Check.ElaborationFrame.movedPart MojoGrimoire.Check.ElaborationFrame.mayEndPart MojoGrimoire.Check.ElaborationFrame.move_visible MojoGrimoire.Check.ElaborationFrame.drop_visible (fingerprint := "12015959167582208572")
For a destruction at any depth inside an owned or mutable variable, the field path determines which pieces become moved and uninitialized, which remain held, and which containing values become touched. In the type and flow passes a well-typed target whose parts may end can be destroyed when initialized, or conditionally even when absent. The theorem gives the entire resulting state, including all variables above and below the visible binding.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.visible MojoGrimoire.Check.ElaborationFrame.Keeps MojoGrimoire.Check.ElaborationFrame.Keeps.pure MojoGrimoire.Check.ElaborationFrame.Keeps.get MojoGrimoire.Check.ElaborationFrame.Keeps.throw MojoGrimoire.Check.ElaborationFrame.Keeps.lift MojoGrimoire.Check.ElaborationFrame.Keeps.bind MojoGrimoire.Check.ElaborationFrame.Keeps.ite MojoGrimoire.Check.ElaborationFrame.Keeps.throwBind MojoGrimoire.Check.ElaborationFrame.keeps_forIn (fingerprint := "5222238813647060209")
The observation at a name is its innermost variable record or its absence. An action preserves that observation when each successful run leaves it equal. This property composes through successive validation steps, branches and loops over ordered lists.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.lookup_keeps MojoGrimoire.Check.ElaborationFrame.placeTy_keeps MojoGrimoire.Check.ElaborationFrame.setVar_other MojoGrimoire.Check.ElaborationFrame.markMoved_keeps MojoGrimoire.Check.ElaborationFrame.instRecord_keeps MojoGrimoire.Check.ElaborationFrame.dropCall_keeps MojoGrimoire.Check.ElaborationFrame.flowThrow_keeps MojoGrimoire.Check.ElaborationFrame.checkPartEnd_keeps MojoGrimoire.Check.ElaborationFrame.noOwnOrigin_keeps MojoGrimoire.Check.ElaborationFrame.checkDrop_keeps (fingerprint := "2764617656694314284")
Variable lookup, type and ownership checks, and recording destructor instantiations preserve every visible binding. Recording a move can replace the binding at its target root. A successful strict or conditional destruction therefore preserves the full variable records of all other roots in every phase, whether it ends a value of its own or the element an assignment replaces.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.checkReplaced_keeps MojoGrimoire.Check.ElaborationFrame.checkDrop_target_irrelevant (fingerprint := "10167284974733972304")
Ending the old value that an assignment replaces in place checks a read of the place and its end; it preserves every visible binding. The place an assignment names changes the checks of no place that is not an element.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.requireInit_keeps MojoGrimoire.Check.ElaborationFrame.readPlace_keeps MojoGrimoire.Check.ElaborationFrame.endDrops_keeps (fingerprint := "1044697434615216934")
An expression boundary may destroy several places, replace an old value through a mutable reference, or replace the element an assignment builds its value in. The second case validates the reference and the destruction of every possible referent. For every successful boundary, validation preserves the variable record of a root distinct from the explicit targets.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.AllRoots MojoGrimoire.Check.ElaborationFrame.allRoots_union MojoGrimoire.Check.ElaborationFrame.declared_roots MojoGrimoire.Check.ElaborationFrame.declaredBlock_roots MojoGrimoire.Check.ElaborationFrame.function_owned_roots MojoGrimoire.Check.ElaborationFrame.AllRoots.canonical MojoGrimoire.Check.ElaborationFrame.other_temp (fingerprint := "1473068859090599733")
Every owned slot collected from an ordinary function’s parameters and local declarations is a whole variable. Nested blocks and the naming of temporaries preserve that fact, because the scan covers the resulting declarations. Ordinary names differ from all generated cell names.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.sourceCleanup_keeps_root (fingerprint := "7122837194847868459")
Let an ordinary variable be live after a source expression, with every owned place at that root represented by the whole variable. Every successful cleanup taken from the schedule of the explicit expression preserves its complete visible variable record. This holds for any selected part of the schedule, including cleanup deferred until a getter runs. The condition on owned places holds for every ordinary function and distinguishes receiver fields in destructors.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.stmt_drop MojoGrimoire.Check.ElaborationFrame.drops_map_keeps MojoGrimoire.Check.ElaborationFrame.drops_keeps MojoGrimoire.Check.ElaborationFrame.entryDrops_keeps (fingerprint := "17194393467717392764")
Block validation clears its operand history and validates each inserted destruction in sequence. For an ordinary function, every variable that is live on entry to the explicit body retains its original binding through successful validation of the function’s destruction preamble.
:::
