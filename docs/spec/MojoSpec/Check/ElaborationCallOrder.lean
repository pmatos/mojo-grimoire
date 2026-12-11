import VersoManual
import MojoGrimoire.Check.ElaborationCallOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Order and retries in argument validation" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallInput.no_reject_after MojoGrimoire.Check.CallInput.typed_first_ok MojoGrimoire.Check.CallInput.copy_last_ok MojoGrimoire.Check.CallInput.exclusive_state MojoGrimoire.Check.CallInput.order_ok
An accepted call has passed its ordinary parameter matching and exclusivity requirements. Retrying a failed type check or implicit copy can change which error is reported. A successful call retains the original matching result and change marks.
:::

:::readable MojoGrimoire.Check.CallInput.type_readonly MojoGrimoire.Check.CallInput.shape_readonly MojoGrimoire.Check.CallInput.readonly_try MojoGrimoire.Check.CallInput.readonly_mapM MojoGrimoire.Check.CallInput.shapes_readonly MojoGrimoire.Check.CallInput.subscripts_readonly MojoGrimoire.Check.CallInput.passed_state MojoGrimoire.Check.CallInput.location_state MojoGrimoire.Check.CallInput.generic_state MojoGrimoire.Check.CallInput.method_locs_state MojoGrimoire.Check.CallInput.inplace_state MojoGrimoire.Check.CallInput.reject_called_state MojoGrimoire.Check.CallInput.resolve_callee_state MojoGrimoire.Check.CallInput.type_first_state MojoGrimoire.Check.CallInput.operandTy_place_readonly MojoGrimoire.Check.CallInput.seqCallMisfit_places_readonly
Finding a place's type and following its path through fields and subscripts, with or without a fallback when it cannot be typed, and taking argument locations with their shapes, those of a generic parameter included, testing the receiver of an in-place operation, asking whether a name is shadowed, resolving the callee's signature and probing types ahead of the arguments, reading the type of a place, and finding the misfit of a call of a comparison method from the receiver and its named operand, preserve the starting state on success.
:::


:::readable MojoGrimoire.Check.CallInput.intElem_readonly MojoGrimoire.Check.CallInput.intElemBool_readonly MojoGrimoire.Check.CallInput.tempOrigin_place
Deciding whether a place is the element of an `Int`, and whether a place
may point into a temporary, reads the state and gives an answer: they only
read the declared types of the bindings.
:::

:::readable MojoGrimoire.Check.CallInput.throughTemp_readonly MojoGrimoire.Check.CallInput.intElemBool_preserves MojoGrimoire.Check.CallInput.throughTemp_run MojoGrimoire.Check.CallInput.tempOrigin_place_ok
Whether a place is reached through a reference reads the state, and gives
an answer. The test for a reference into a temporary at a place reads the
state too, and its answer is the reference's own or the element test's.
:::

```pins
MojoGrimoire.Check.CallInput.method_locs_state 2402126971152524215

MojoGrimoire.Check.CallInput.generic_state 13833316236848137328

MojoGrimoire.Check.CallInput.no_reject_after 6380868093088177926

MojoGrimoire.Check.CallInput.typed_first_ok 16178164978626707099

MojoGrimoire.Check.CallInput.copy_last_ok 6984639721737786530

MojoGrimoire.Check.CallInput.exclusive_state 2489883463712231187

MojoGrimoire.Check.CallInput.order_ok 4100243194330924393

MojoGrimoire.Check.CallInput.type_readonly 13972977201641662889

MojoGrimoire.Check.CallInput.shape_readonly 587192114218244850

MojoGrimoire.Check.CallInput.readonly_try 8125101378920378449

MojoGrimoire.Check.CallInput.readonly_mapM 4143463512941219887

MojoGrimoire.Check.CallInput.shapes_readonly 15022959795606250997

MojoGrimoire.Check.CallInput.subscripts_readonly 11606612965958954490

MojoGrimoire.Check.CallInput.passed_state 12863819528917680785

MojoGrimoire.Check.CallInput.location_state 18330648812893433794

MojoGrimoire.Check.CallInput.inplace_state 8490298051243253532

MojoGrimoire.Check.CallInput.reject_called_state 10983933499938583293

MojoGrimoire.Check.CallInput.type_first_state 291467583098116840

MojoGrimoire.Check.CallInput.operandTy_place_readonly 17674433382600440172

MojoGrimoire.Check.CallInput.seqCallMisfit_places_readonly 5369798902700540949

MojoGrimoire.Check.CallInput.intElem_readonly 13419127012258777123

MojoGrimoire.Check.CallInput.intElemBool_readonly 16286652419116285612

MojoGrimoire.Check.CallInput.tempOrigin_place 16244851696478435902

MojoGrimoire.Check.CallInput.throughTemp_readonly 16772906982758652239

MojoGrimoire.Check.CallInput.intElemBool_preserves 1134644442536703350

MojoGrimoire.Check.CallInput.throughTemp_run 1003811386188815290

MojoGrimoire.Check.CallInput.tempOrigin_place_ok 13724113644614325757

MojoGrimoire.Check.CallInput.resolve_callee_state 14881113630368330494
```
