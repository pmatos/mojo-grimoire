import VersoManual
import MojoGrimoire.Check.ElaborationSlots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the lifetime of a whole slot" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.SlotPreservation.whole MojoGrimoire.Check.SlotPreservation.vacant MojoGrimoire.Check.SlotPreservation.replace_visible
An initialized whole variable records one held root. A blank or destroyed one records the root as uninitialized and retains its previous move history. Replacing the innermost matching variable leaves every other variable in the same position, including any older names it shadows.
:::

:::readable MojoGrimoire.Check.SlotPreservation.drop_whole MojoGrimoire.Check.SlotPreservation.dropIfPresent_vacant MojoGrimoire.Check.SlotPreservation.drop_vacant_rejects
Type and flow validation accept a strict or conditional destruction of a whole owned local or mutable parameter and record that the whole value moved. A conditional destruction of an empty slot keeps it empty. On a reachable path the flow pass rejects a strict destruction of that same empty slot. The equalities specify the complete validation state, including unchanged neighboring variables.
:::

:::readable MojoGrimoire.Check.SlotPreservation.fill_vacant MojoGrimoire.Check.SlotPreservation.fill_then_drop
Filling a blank hidden slot at its own type clears its move history. Composing that check with a strict destruction succeeds for every generated temporary name and type in the type and flow passes. The surrounding scope and validation state remain available exactly as before.
:::

:::readable MojoGrimoire.Check.SlotPreservation.pushed_slot MojoGrimoire.Check.SlotPreservation.tempName_ne_discard MojoGrimoire.Check.SlotPreservation.declared_slot MojoGrimoire.Check.SlotPreservation.check_decl_then_drop MojoGrimoire.Check.SlotPreservation.check_decl_fill_drop
After validation accepts an initialized declaration of a name other than `_`, which a typed discard uses and which no generated temporary name is, immediately destroying its root succeeds. This holds for every initializer, including one that changes other variables. After an accepted blank declaration with a generated temporary name, filling it at its declared type and destroying it also succeeds. Each result specifies the validation state after the inserted operations.
:::

:::readable MojoGrimoire.Check.SlotPreservation.checkBlock_singleton MojoGrimoire.Check.SlotPreservation.checkBlock_append MojoGrimoire.Check.SlotPreservation.checkBlock_decl_drop
A one-statement block clears its operand change history. Checking a block followed by more statements continues from its resulting state. Consequently block validation accepts an additional strict destruction after any accepted initialized declaration of a name other than `_` and records the move of exactly that local.
:::

:::readable MojoGrimoire.Check.SlotPreservation.locSlots_nullary MojoGrimoire.Check.SlotPreservation.keptSlots_nullary MojoGrimoire.Check.SlotPreservation.elab_terminal_call MojoGrimoire.Check.SlotPreservation.elabFun_single_call MojoGrimoire.Check.SlotPreservation.checkBlock_elabFun_single_call
Consider a function with no parameters whose only statement declares a managed local, not named `_`, initialized by a call with no arguments. Its new local is unused. Making ownership explicit produces the declaration and a strict destruction of that local. If the original body is valid, the explicit body is valid in the same declaration environment in the type and flow passes. Its final state records the move. This applies to every such function and callee in that environment.
:::

```pins
MojoGrimoire.Check.SlotPreservation.whole 3994589350555320330

MojoGrimoire.Check.SlotPreservation.vacant 3273686645544050382

MojoGrimoire.Check.SlotPreservation.replace_visible 4056750857077261090

MojoGrimoire.Check.SlotPreservation.drop_whole 12671864476586178148

MojoGrimoire.Check.SlotPreservation.dropIfPresent_vacant 6824265486412424894

MojoGrimoire.Check.SlotPreservation.drop_vacant_rejects 11327258394667741529

MojoGrimoire.Check.SlotPreservation.fill_vacant 13145793253350602711

MojoGrimoire.Check.SlotPreservation.fill_then_drop 1880285542729284255

MojoGrimoire.Check.SlotPreservation.pushed_slot 5209832680686280588

MojoGrimoire.Check.SlotPreservation.declared_slot 5276890282619868352

MojoGrimoire.Check.SlotPreservation.tempName_ne_discard 12703813773483109013

MojoGrimoire.Check.SlotPreservation.check_decl_then_drop 14657249439794573640

MojoGrimoire.Check.SlotPreservation.check_decl_fill_drop 11931134918046525589

MojoGrimoire.Check.SlotPreservation.checkBlock_singleton 8686264757112963892

MojoGrimoire.Check.SlotPreservation.checkBlock_append 15981760826680974363

MojoGrimoire.Check.SlotPreservation.checkBlock_decl_drop 14015927210402762380

MojoGrimoire.Check.SlotPreservation.locSlots_nullary 11239229643032181164

MojoGrimoire.Check.SlotPreservation.keptSlots_nullary 16383845120567258911

MojoGrimoire.Check.SlotPreservation.elab_terminal_call 17931044866532727118

MojoGrimoire.Check.SlotPreservation.elabFun_single_call 5231619318688953682

MojoGrimoire.Check.SlotPreservation.checkBlock_elabFun_single_call 11500958279987017380
```
