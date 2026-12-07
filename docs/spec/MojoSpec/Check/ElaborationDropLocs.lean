import VersoManual
import MojoGrimoire.Check.ElaborationDropLocs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where a wrapped operand points" =>

:::moduleDocs (fingerprint := "3999173991814138180")
:::

Releases do not change where an operand points. A wrapping of a located operand is located exactly where the operand is, with the same origins once the releases in their indices are erased, and may be changed through exactly when the operand may; it is read late exactly when the operand is, and from the same places, erased. Finding these leaves the state as it was and never fails, so in two states of the same shape the two are related directly.

:::readable MojoGrimoire.Check.TypeCleanup.Relates MojoGrimoire.Check.TypeCleanup.Relates.ret MojoGrimoire.Check.TypeCleanup.Relates.bind MojoGrimoire.Check.TypeCleanup.Agrees.relates MojoGrimoire.Check.TypeCleanup.Relates.tracks (fingerprint := "2156110441290762640")
*Definition: related checks.* Two checks are related when each succeeds and leaves its own state as it was, with values related as asked. A value and a sequence of such checks are related, two checks that agree are related by equality, and related checks track each other in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.locStrip MojoGrimoire.Check.TypeCleanup.StripEq MojoGrimoire.Check.TypeCleanup.LocRel MojoGrimoire.Check.TypeCleanup.LocRel.cases MojoGrimoire.Check.TypeCleanup.strip_append (fingerprint := "12320137021408256921")
*Definition: the same location up to erasure.* Two lists of places are the same once each place's releases are erased. Two answers to where an operand points are the same when both say it points nowhere, or both give origins that are the same once erased, and the same answer to whether it may be changed through. Appending lists that are the same once erased gives such lists.
:::

:::readable MojoGrimoire.Check.TypeCleanup.findVar_relates MojoGrimoire.Check.TypeCleanup.passedMutable_wraps MojoGrimoire.Check.TypeCleanup.placeMutable_wraps MojoGrimoire.Check.TypeCleanup.MutableWraps MojoGrimoire.Check.TypeCleanup.passedMutable_mutableWraps MojoGrimoire.Check.TypeCleanup.resolved_wraps (fingerprint := "17053308594267801033")
*Definition: a test of mutability that ignores releases.* Whether a variable hides a name is the same in two states of the same shape. Whether a place may be changed, or passes on a mutable reference, depends only on its variable and on whether it goes through a transfer, which its releases do not change, so that test gives the same answer at a place and at a wrapping of it. So the locations of a place and of a wrapping of it are the same once erased, with the same answer of any such test.
:::

:::readable MojoGrimoire.Check.TypeCleanup.locOfAs_withDropsOf MojoGrimoire.Check.TypeCleanup.lateCall_withDropsOf MojoGrimoire.Check.TypeCleanup.methodProbe_wraps MojoGrimoire.Check.TypeCleanup.lateCall_wraps MojoGrimoire.Check.TypeCleanup.lateArgs_wraps (fingerprint := "14112049725039812319")
An operation under releases points where the operation does, and is read late exactly when it is. The signature of a method called on a place is the one called on a wrapping of the place. So a wrapping is read late exactly where the operand is, and so are the origin arguments of a call.
:::

:::readable MojoGrimoire.Check.TypeCleanup.locOfAs_wraps MojoGrimoire.Check.TypeCleanup.originsOf_wraps MojoGrimoire.Check.TypeCleanup.locOf_wraps MojoGrimoire.Check.TypeCleanup.locsOf_wraps (fingerprint := "18079600323548726790")
A wrapping is a located operand exactly where the operand is, with the same origins once erased, also through the origin arguments of a call, a temporary among them left out alike, whichever test of mutability that ignores releases decides what it passes on. So the places a wrapping points into are the operand's, erased.
:::

:::readable MojoGrimoire.Check.TypeCleanup.locsOf_withDropsOf MojoGrimoire.Check.TypeCleanup.lateLocs_callOf MojoGrimoire.Check.TypeCleanup.lateLocs_plain MojoGrimoire.Check.TypeCleanup.lateLocs_wraps MojoGrimoire.Check.TypeCleanup.lateLocsList_wraps (fingerprint := "9989962862575869498")
A call under releases is read late as the call is, from its arguments when it is a subscript read late and else from its origins; any other operand that is no place is read late from its origins. So a wrapping, and a list of wrappings, are read late from the places the source is read from, erased.
:::
