import VersoManual
import MojoGrimoire.Check.ElaborationCallOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Order and retries in argument validation" =>

:::moduleDocs (fingerprint := "11879698460800789127")
:::

:::readable MojoGrimoire.Check.CallInput.no_reject_after MojoGrimoire.Check.CallInput.typed_first_ok MojoGrimoire.Check.CallInput.copy_last_ok MojoGrimoire.Check.CallInput.exclusive_state MojoGrimoire.Check.CallInput.order_ok (fingerprint := "8415300519456243733")
An accepted call has passed its ordinary parameter matching and exclusivity requirements. Retrying a failed type check or implicit copy can change which error is reported. A successful call retains the original matching result and change marks.
:::

:::readable MojoGrimoire.Check.CallInput.type_readonly MojoGrimoire.Check.CallInput.shape_readonly MojoGrimoire.Check.CallInput.readonly_try MojoGrimoire.Check.CallInput.readonly_mapM MojoGrimoire.Check.CallInput.shapes_readonly MojoGrimoire.Check.CallInput.subscripts_readonly MojoGrimoire.Check.CallInput.passed_state MojoGrimoire.Check.CallInput.location_state MojoGrimoire.Check.CallInput.inplace_state MojoGrimoire.Check.CallInput.reject_called_state MojoGrimoire.Check.CallInput.type_first_state MojoGrimoire.Check.CallInput.operandTy_place_readonly MojoGrimoire.Check.CallInput.seqCallMisfit_places_readonly (fingerprint := "17045417148385878161")
Finding a place's type and following its path through fields and subscripts, with or without a fallback when it cannot be typed, and taking argument locations with their shapes, testing the receiver of an in-place operation, asking whether a name is shadowed and probing types ahead of the arguments, reading the type of a place, and finding the misfit of a call of a comparison method from the receiver and its named operand, preserve the starting state on success.
:::


:::readable MojoGrimoire.Check.CallInput.intElem_readonly MojoGrimoire.Check.CallInput.intElemBool_readonly MojoGrimoire.Check.CallInput.tempOrigin_place (fingerprint := "12352623529537824621")
Deciding whether a place is the element of an `Int`, and whether a place
may point into a temporary, reads the state and gives an answer: they only
read the declared types of the bindings.
:::

:::readable MojoGrimoire.Check.CallInput.throughTemp_readonly MojoGrimoire.Check.CallInput.intElemBool_preserves MojoGrimoire.Check.CallInput.throughTemp_run MojoGrimoire.Check.CallInput.tempOrigin_place_ok (fingerprint := "7300606505074624045")
Whether a place is reached through a reference reads the state, and gives
an answer. The test for a reference into a temporary at a place reads the
state too, and its answer is the reference's own or the element test's.
:::
