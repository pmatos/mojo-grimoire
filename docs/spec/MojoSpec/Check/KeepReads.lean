import VersoManual
import MojoGrimoire.Check.KeepReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checks that read the state" =>

:::moduleDocs (fingerprint := "16600284782071161633")
:::

The checks that a place is mutable or in place, that a call is no
variable, the rechecks of delayed loads, and the probes of the places a
value refers to read the state. Recording a change, an instantiation of a
destructor or a call changes no variable record.

:::readable MojoGrimoire.Check.Untouched.requireMutable_readonly MojoGrimoire.Check.Untouched.requireInPlace_readonly MojoGrimoire.Check.Untouched.rejectCalledVar_readonly MojoGrimoire.Check.Untouched.rejectFolded_readonly MojoGrimoire.Check.Untouched.refResult_readonly MojoGrimoire.Check.Untouched.passIntElem_readonly MojoGrimoire.Check.Untouched.typeFirst_readonly MojoGrimoire.Check.Untouched.returnsRef_readonly (fingerprint := "9265623439057794981")
Requiring a mutable place or a place in place, rejecting a call of a
variable or a constant test, finding the reference a result returns,
passing an element of an `Int`, typing a step first, and deciding whether
an expression returns a reference, read the state.
:::

:::readable MojoGrimoire.Check.Untouched.tempOrigin_readonly MojoGrimoire.Check.Untouched.tempArgs_readonly MojoGrimoire.Check.Untouched.lateLocs_readonly MojoGrimoire.Check.Untouched.lateLocsList_readonly MojoGrimoire.Check.Untouched.nestedLocs_readonly MojoGrimoire.Check.Untouched.elemLocs_readonly MojoGrimoire.Check.Untouched.elemLocsList_readonly MojoGrimoire.Check.Untouched.literalLocs_readonly (fingerprint := "7333305032439533173")
Deciding whether an expression or its arguments have a temporary as their
origin, and finding the places that a value, a nested value, the elements
of a literal at any depth, or a literal read late, read the state.
:::

:::readable MojoGrimoire.Check.Untouched.recheckLocs_readonly MojoGrimoire.Check.Untouched.recheckPlaces_readonly MojoGrimoire.Check.Untouched.recheckLiterals_readonly MojoGrimoire.Check.Untouched.recheckArgs_readonly MojoGrimoire.Check.Untouched.recheckIntElemArgs_readonly MojoGrimoire.Check.Untouched.locationArgs_readonly MojoGrimoire.Check.Untouched.changedArgs_readonly (fingerprint := "10360993142573680705")
Rechecking the places, literals and arguments whose loads were delayed,
and finding the locations and the changed places of arguments, read the
state.
:::

:::readable MojoGrimoire.Check.Untouched.throughGetter_readonly MojoGrimoire.Check.Untouched.copiedValue_readonly MojoGrimoire.Check.Untouched.copyPlace_readonly MojoGrimoire.Check.Untouched.passPlace_readonly (fingerprint := "1582232311588515730")
Reading through a getter, deciding whether a value is copied, and copying
or passing a place read the state.
:::

:::readable MojoGrimoire.Check.Untouched.recordChange_vars MojoGrimoire.Check.Untouched.changePlace_vars MojoGrimoire.Check.Untouched.subscript_vars MojoGrimoire.Check.Untouched.instRecord_vars MojoGrimoire.Check.Untouched.instThrow_vars MojoGrimoire.Check.Untouched.instCall_vars (fingerprint := "9408309386130471574")
Recording the change of a place, a subscript, an instantiation of a
destructor, or the instantiation of a call or of its error keeps the
variable records.
:::
