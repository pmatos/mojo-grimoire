import VersoManual
import MojoGrimoire.Check.ElaborationCallSlots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Whole slots used by a call" =>

:::moduleDocs (fingerprint := "16502247237259023255")
:::

:::readable MojoGrimoire.Check.CallLive.mem_union MojoGrimoire.Check.CallLive.mem_collect MojoGrimoire.Check.CallLive.reserved (fingerprint := "16301012821209715462")
A call keeps every slot of a borrowed operand until entry, including a slot that another operand passes by value. Combining operand slots keeps every place in either input.
:::

:::readable MojoGrimoire.Check.CallLive.places MojoGrimoire.Check.CallLive.direct_inputs MojoGrimoire.Check.CallLive.op_args MojoGrimoire.Check.CallLive.inputs (fingerprint := "6118904461904086771")
When every named variable denotes its own whole slot, its direct contribution is exactly that slot. Reading a list of these simple operands introduces no inner destruction, regardless of how often the same name occurs.
:::

:::readable MojoGrimoire.Check.CallLive.distinct_union MojoGrimoire.Check.CallLive.distinct_collect MojoGrimoire.Check.CallLive.distinct_drops (fingerprint := "12957671427171347156")
Given a distinct owned-slot order and distinct slots within each operand, the combined pre-call and post-call destruction lists contain no duplicates. Several operands may share a slot.
:::

:::readable MojoGrimoire.Check.CallLive.selected_root MojoGrimoire.Check.CallLive.retained_arguments MojoGrimoire.Check.CallLive.call_available (fingerprint := "4784190757528427259")
Each selected whole root belongs to the argument list, is owned and has no later use. Readable owned roots and readable retained bindings therefore suffice for the actual pre-call and post-call groups.
:::

:::readable MojoGrimoire.Check.CallLive.transferredArgs_places (fingerprint := "6156522924359099729")
A call over named places transfers none, so no slot is moved out of the arguments' places.
:::
