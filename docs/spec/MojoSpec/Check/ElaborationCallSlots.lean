import VersoManual
import MojoGrimoire.Check.ElaborationCallSlots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Whole slots used by a call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallLive.mem_union MojoGrimoire.Check.CallLive.mem_collect MojoGrimoire.Check.CallLive.reserved
A call keeps every slot of a borrowed operand until entry, including a slot that another operand passes by value. Combining operand slots keeps every place in either input.
:::

:::readable MojoGrimoire.Check.CallLive.places MojoGrimoire.Check.CallLive.direct_inputs MojoGrimoire.Check.CallLive.op_args MojoGrimoire.Check.CallLive.inputs
When every named variable denotes its own whole slot, its direct contribution is exactly that slot. Reading a list of these simple operands introduces no inner destruction, regardless of how often the same name occurs.
:::

:::readable MojoGrimoire.Check.CallLive.distinct_union MojoGrimoire.Check.CallLive.distinct_collect MojoGrimoire.Check.CallLive.distinct_drops
Given a distinct owned-slot order and distinct slots within each operand, the combined pre-call and post-call destruction lists contain no duplicates. Several operands may share a slot.
:::

:::readable MojoGrimoire.Check.CallLive.selected_root MojoGrimoire.Check.CallLive.retained_arguments MojoGrimoire.Check.CallLive.call_available
Each selected whole root belongs to the argument list, is owned and has no later use. Readable owned roots and readable retained bindings therefore suffice for the actual pre-call and post-call groups.
:::

:::readable MojoGrimoire.Check.CallLive.transferredArgs_places
A call over named places transfers none, so no slot is moved out of the arguments' places.
:::

```pins
MojoGrimoire.Check.CallLive.mem_union 11758886168019542763

MojoGrimoire.Check.CallLive.mem_collect 3673674544986613712

MojoGrimoire.Check.CallLive.reserved 7058435460927652905

MojoGrimoire.Check.CallLive.places 517645144556171448

MojoGrimoire.Check.CallLive.direct_inputs 9321195420959125166

MojoGrimoire.Check.CallLive.op_args 13144580697761506194

MojoGrimoire.Check.CallLive.inputs 7094151365440336848

MojoGrimoire.Check.CallLive.distinct_union 14618438776617857883

MojoGrimoire.Check.CallLive.distinct_collect 2935512442858122515

MojoGrimoire.Check.CallLive.distinct_drops 7722551519661452676

MojoGrimoire.Check.CallLive.selected_root 12609565501125692883

MojoGrimoire.Check.CallLive.retained_arguments 4447177434149801480

MojoGrimoire.Check.CallLive.call_available 10554343385949132148

MojoGrimoire.Check.CallLive.transferredArgs_places 6156522924359099729
```
