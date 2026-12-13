import VersoManual
import MojoGrimoire.Check.KeepReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checks that read the state" =>

:::moduleDocs
:::

The checks that a place is mutable or in place, the rechecks of delayed
loads, and the probes of the places a value refers to read the state. Recording a change, an instantiation of a
destructor or a call preserves all variable records and reachability.

:::readable MojoGrimoire.Check.Untouched.requireMutable_readonly MojoGrimoire.Check.Untouched.requireInPlace_readonly MojoGrimoire.Check.Untouched.rejectFolded_readonly MojoGrimoire.Check.Untouched.refResult_readonly MojoGrimoire.Check.Untouched.passIntElem_readonly MojoGrimoire.Check.Untouched.returnsRef_readonly
Requiring a mutable place or a place in place, rejecting a constant test,
finding the reference a result returns, passing an element of an `Int`,
and deciding whether an expression returns a reference, read the state.
:::

:::readable MojoGrimoire.Check.Untouched.tempOrigin_readonly MojoGrimoire.Check.Untouched.tempArgs_readonly MojoGrimoire.Check.Untouched.lateLocs_readonly MojoGrimoire.Check.Untouched.lateLocsList_readonly MojoGrimoire.Check.Untouched.nestedLocs_readonly MojoGrimoire.Check.Untouched.elemLocs_readonly MojoGrimoire.Check.Untouched.elemLocsList_readonly MojoGrimoire.Check.Untouched.literalLocs_readonly
Deciding whether an expression or its arguments have a temporary as their
origin, and finding the places that a value, a nested value, the elements
of a literal at any depth, or a literal read late, read the state.
:::

:::readable MojoGrimoire.Check.Untouched.recheckLocs_readonly MojoGrimoire.Check.Untouched.recheckPlaces_readonly MojoGrimoire.Check.Untouched.recheckLiterals_readonly MojoGrimoire.Check.Untouched.recheckArgs_readonly MojoGrimoire.Check.Untouched.recheckIntElemArgs_readonly MojoGrimoire.Check.Untouched.locationArgs_readonly MojoGrimoire.Check.Untouched.changedArgs_readonly
Rechecking the places, literals and arguments whose loads were delayed,
and finding the locations and the changed places of arguments, read the
state.
:::

:::readable MojoGrimoire.Check.Untouched.throughGetter_readonly MojoGrimoire.Check.Untouched.copiedValue_readonly MojoGrimoire.Check.Untouched.copyPlace_readonly MojoGrimoire.Check.Untouched.passPlace_readonly
Reading through a getter, deciding whether a value is copied, and copying
or passing a place read the state.
:::

:::readable MojoGrimoire.Check.Untouched.recordChange_vars MojoGrimoire.Check.Untouched.changePlace_vars MojoGrimoire.Check.Untouched.subscript_vars MojoGrimoire.Check.Untouched.instRecord_vars MojoGrimoire.Check.Untouched.instThrow_vars MojoGrimoire.Check.Untouched.instCall_vars MojoGrimoire.Check.Untouched.afterMethod_vars
Recording the change of a place, a subscript, an instantiation of a
destructor, the instantiation of a call or of its error, or what follows a method call,
keeps the
variable records and reachability.
:::

```pins
MojoGrimoire.Check.Untouched.requireMutable_readonly 5273244207070613564

MojoGrimoire.Check.Untouched.requireInPlace_readonly 17344479915371519798

MojoGrimoire.Check.Untouched.rejectFolded_readonly 8361079815598264049

MojoGrimoire.Check.Untouched.refResult_readonly 5764641217803140181

MojoGrimoire.Check.Untouched.passIntElem_readonly 9640873720816802600

MojoGrimoire.Check.Untouched.returnsRef_readonly 7999341924103528969

MojoGrimoire.Check.Untouched.tempOrigin_readonly 9119648482615371848

MojoGrimoire.Check.Untouched.tempArgs_readonly 13342478051634223339

MojoGrimoire.Check.Untouched.lateLocs_readonly 2957507262669794320

MojoGrimoire.Check.Untouched.lateLocsList_readonly 10987846110253159268

MojoGrimoire.Check.Untouched.nestedLocs_readonly 6068264713032187294

MojoGrimoire.Check.Untouched.elemLocs_readonly 11119946563974592616

MojoGrimoire.Check.Untouched.elemLocsList_readonly 11315146059344003803

MojoGrimoire.Check.Untouched.literalLocs_readonly 11554176873712765252

MojoGrimoire.Check.Untouched.recheckLocs_readonly 13116585316304892712

MojoGrimoire.Check.Untouched.recheckPlaces_readonly 6516419137788042306

MojoGrimoire.Check.Untouched.recheckLiterals_readonly 8495205084431669198

MojoGrimoire.Check.Untouched.recheckArgs_readonly 10448016600022726752

MojoGrimoire.Check.Untouched.recheckIntElemArgs_readonly 3860385918018926986

MojoGrimoire.Check.Untouched.locationArgs_readonly 10987145690590643104

MojoGrimoire.Check.Untouched.changedArgs_readonly 3884304548338771563

MojoGrimoire.Check.Untouched.throughGetter_readonly 16868129913668993072

MojoGrimoire.Check.Untouched.copiedValue_readonly 642450588719475014

MojoGrimoire.Check.Untouched.copyPlace_readonly 1530095270109308220

MojoGrimoire.Check.Untouched.passPlace_readonly 9701236467642881263

MojoGrimoire.Check.Untouched.recordChange_vars 671114663887484697

MojoGrimoire.Check.Untouched.changePlace_vars 10387626085253718021

MojoGrimoire.Check.Untouched.subscript_vars 17318826613267163216

MojoGrimoire.Check.Untouched.instRecord_vars 15687363424487354652

MojoGrimoire.Check.Untouched.instThrow_vars 2612170386517244717

MojoGrimoire.Check.Untouched.instCall_vars 10555252336342627192

MojoGrimoire.Check.Untouched.afterMethod_vars 3820369876738028152
```
