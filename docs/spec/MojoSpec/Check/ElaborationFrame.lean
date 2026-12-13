import VersoManual
import MojoGrimoire.Check.ElaborationFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checker state after a destruction" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ElaborationFrame.movedPart MojoGrimoire.Check.ElaborationFrame.mayEndPart MojoGrimoire.Check.ElaborationFrame.move_visible MojoGrimoire.Check.ElaborationFrame.drop_visible
For a destruction at any depth inside an owned or mutable variable, the field path determines which pieces become moved and uninitialized, which remain held, and which containing values become touched. In the type and flow passes a well-typed target whose parts may end can be destroyed when initialized, or conditionally even when absent. The theorem gives the entire resulting state, including all variables above and below the visible binding.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.visible MojoGrimoire.Check.ElaborationFrame.Keeps MojoGrimoire.Check.ElaborationFrame.Keeps.pure MojoGrimoire.Check.ElaborationFrame.Keeps.get MojoGrimoire.Check.ElaborationFrame.Keeps.throw MojoGrimoire.Check.ElaborationFrame.Keeps.lift MojoGrimoire.Check.ElaborationFrame.Keeps.bind MojoGrimoire.Check.ElaborationFrame.Keeps.ite MojoGrimoire.Check.ElaborationFrame.Keeps.throwBind MojoGrimoire.Check.ElaborationFrame.keeps_forIn
The observation at a name is its innermost variable record or its absence. An action preserves that observation when each successful run leaves it equal. This property composes through successive validation steps, branches and loops over ordered lists.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.lookup_keeps MojoGrimoire.Check.ElaborationFrame.placeTy_keeps MojoGrimoire.Check.ElaborationFrame.setVar_other MojoGrimoire.Check.ElaborationFrame.markMoved_keeps MojoGrimoire.Check.ElaborationFrame.instRecord_keeps MojoGrimoire.Check.ElaborationFrame.dropCall_keeps MojoGrimoire.Check.ElaborationFrame.flowThrow_keeps MojoGrimoire.Check.ElaborationFrame.checkPartEnd_keeps MojoGrimoire.Check.ElaborationFrame.noOwnOrigin_keeps MojoGrimoire.Check.ElaborationFrame.checkDrop_keeps
Variable lookup, type and ownership checks, and recording destructor instantiations preserve every visible binding. Recording a move can replace the binding at its target root. A successful strict or conditional destruction therefore preserves the full variable records of all other roots in every phase, whether it ends a value of its own or the element an assignment replaces.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.checkReplaced_keeps MojoGrimoire.Check.ElaborationFrame.checkDrop_target_irrelevant
Ending the old value that an assignment replaces in place checks a read of the place and its end; it preserves every visible binding. The place an assignment names changes the checks of no place that is not an element.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.requireInit_keeps MojoGrimoire.Check.ElaborationFrame.readPlace_keeps MojoGrimoire.Check.ElaborationFrame.endDrops_keeps
An expression boundary may destroy several places, replace an old value through a mutable reference, or replace the element an assignment builds its value in. The second case validates the reference and the destruction of every possible referent. For every successful boundary, validation preserves the variable record of a root distinct from the explicit targets.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.AllRoots MojoGrimoire.Check.ElaborationFrame.allRoots_union MojoGrimoire.Check.ElaborationFrame.declared_roots MojoGrimoire.Check.ElaborationFrame.declaredBlock_roots MojoGrimoire.Check.ElaborationFrame.function_owned_roots MojoGrimoire.Check.ElaborationFrame.AllRoots.canonical MojoGrimoire.Check.ElaborationFrame.other_temp
Every owned slot collected from an ordinary function’s parameters and local declarations is a whole variable. Nested blocks and the naming of temporaries preserve that fact, because the scan covers the resulting declarations. Ordinary names differ from all generated cell names.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.sourceCleanup_keeps_root
Let an ordinary variable be live after a source expression, with every owned place at that root represented by the whole variable. Every successful cleanup taken from the schedule of the explicit expression preserves its complete visible variable record. This holds for any selected part of the schedule, including cleanup deferred until a getter runs. The condition on owned places holds for every ordinary function and distinguishes receiver fields in destructors.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.stmt_drop MojoGrimoire.Check.ElaborationFrame.drops_map_keeps MojoGrimoire.Check.ElaborationFrame.drops_keeps MojoGrimoire.Check.ElaborationFrame.entryDrops_keeps
Block validation clears its operand history and validates each inserted destruction in sequence. For an ordinary function, every variable that is live on entry to the explicit body retains its original binding through successful validation of the function’s destruction preamble.
:::

:::readable MojoGrimoire.Check.ElaborationFrame.rejectLackedMember_keeps
The rule of a member that a struct's name lacks keeps every binding.
:::

```pins
MojoGrimoire.Check.ElaborationFrame.movedPart 5736545539028390716

MojoGrimoire.Check.ElaborationFrame.mayEndPart 5191258257435710886

MojoGrimoire.Check.ElaborationFrame.move_visible 17588046009552458370

MojoGrimoire.Check.ElaborationFrame.drop_visible 10308178613720372247

MojoGrimoire.Check.ElaborationFrame.visible 1146930031483873003

MojoGrimoire.Check.ElaborationFrame.Keeps 10210349912796820861

MojoGrimoire.Check.ElaborationFrame.Keeps.pure 3948013088750185132

MojoGrimoire.Check.ElaborationFrame.Keeps.get 8830879650383878749

MojoGrimoire.Check.ElaborationFrame.Keeps.throw 10486251631302907401

MojoGrimoire.Check.ElaborationFrame.Keeps.lift 4376024219585911387

MojoGrimoire.Check.ElaborationFrame.Keeps.bind 15091957489838246749

MojoGrimoire.Check.ElaborationFrame.Keeps.ite 13860964830790801880

MojoGrimoire.Check.ElaborationFrame.Keeps.throwBind 18164802014320955106

MojoGrimoire.Check.ElaborationFrame.keeps_forIn 17973611101119318804

MojoGrimoire.Check.ElaborationFrame.lookup_keeps 14585423000926588101

MojoGrimoire.Check.ElaborationFrame.placeTy_keeps 16146351398108307998

MojoGrimoire.Check.ElaborationFrame.setVar_other 7355717271155751158

MojoGrimoire.Check.ElaborationFrame.markMoved_keeps 9197438170538342105

MojoGrimoire.Check.ElaborationFrame.instRecord_keeps 17013840596622530792

MojoGrimoire.Check.ElaborationFrame.dropCall_keeps 9595514125688216274

MojoGrimoire.Check.ElaborationFrame.flowThrow_keeps 5839952677113838037

MojoGrimoire.Check.ElaborationFrame.checkPartEnd_keeps 11921125581746583246

MojoGrimoire.Check.ElaborationFrame.noOwnOrigin_keeps 4608700023084206207

MojoGrimoire.Check.ElaborationFrame.checkDrop_keeps 16218992237626361473

MojoGrimoire.Check.ElaborationFrame.checkReplaced_keeps 11092939729864773293

MojoGrimoire.Check.ElaborationFrame.checkDrop_target_irrelevant 16062471959972610626

MojoGrimoire.Check.ElaborationFrame.requireInit_keeps 7628694324728079123

MojoGrimoire.Check.ElaborationFrame.readPlace_keeps 10302838680950831646

MojoGrimoire.Check.ElaborationFrame.endDrops_keeps 338298004147544847

MojoGrimoire.Check.ElaborationFrame.AllRoots 10682666431350472970

MojoGrimoire.Check.ElaborationFrame.allRoots_union 12031481352709230614

MojoGrimoire.Check.ElaborationFrame.declared_roots 11904650365344807364

MojoGrimoire.Check.ElaborationFrame.declaredBlock_roots 9396106162795550459

MojoGrimoire.Check.ElaborationFrame.function_owned_roots 14271473368091008158

MojoGrimoire.Check.ElaborationFrame.AllRoots.canonical 15743618037059866739

MojoGrimoire.Check.ElaborationFrame.other_temp 506043980538554023

MojoGrimoire.Check.ElaborationFrame.sourceCleanup_keeps_root 7122837194847868459

MojoGrimoire.Check.ElaborationFrame.stmt_drop 4872083102521137118

MojoGrimoire.Check.ElaborationFrame.drops_keeps 4500148894467740940

MojoGrimoire.Check.ElaborationFrame.entryDrops_keeps 215959009757015154

MojoGrimoire.Check.ElaborationFrame.drops_map_keeps 4832035880605952643

MojoGrimoire.Check.ElaborationFrame.rejectLackedMember_keeps 7045954674473287835
```
