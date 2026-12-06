import VersoManual
import MojoGrimoire.Check.ElaborationDropCallOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of a wrapped call" =>

:::moduleDocs (fingerprint := "10445598489519517875")
:::

The locations that a call's arguments pass are the same once the releases in their indices are erased, so the exclusivity of those locations is violated at the wrapping exactly where it is at the source.

:::readable MojoGrimoire.Check.TypeCleanup.throughTemp_wraps MojoGrimoire.Check.TypeCleanup.throughTemp_agrees MojoGrimoire.Check.TypeCleanup.tempOrigin_withDropsOf MojoGrimoire.Check.TypeCleanup.tempOrigin_wraps (fingerprint := "13808129431341503401")
A place is reached through a reference into a temporary exactly where its wrapping is, in two states of the same shape. So a wrapped operand may point into a temporary exactly where its source may.
:::

:::readable MojoGrimoire.Check.TypeCleanup.mayChange_wraps MojoGrimoire.Check.TypeCleanup.mayChange_agrees MojoGrimoire.Check.TypeCleanup.allM_mayChange MojoGrimoire.Check.TypeCleanup.passStrip MojoGrimoire.Check.TypeCleanup.PassedRel MojoGrimoire.Check.TypeCleanup.passedPlace_wraps MojoGrimoire.Check.TypeCleanup.locationArgs_wraps (fingerprint := "14235922665985337459")
A place may be changed through exactly where its wrapping may, so the locations of the arguments are the source's, erased.
:::

:::readable MojoGrimoire.Check.TypeCleanup.overlaps_strip MojoGrimoire.Check.TypeCleanup.exclCond MojoGrimoire.Check.TypeCleanup.exclCond_strip MojoGrimoire.Check.TypeCleanup.tracks_exclusive (fingerprint := "15908013635017199548")
Whether two locations overlap depends only on their variable and fields, which erasure keeps. So the exclusivity check rejects a location at the wrapping exactly where it does at the source.
:::

:::readable MojoGrimoire.Check.TypeCleanup.copyLast_err MojoGrimoire.Check.TypeCleanup.tracks_copyLast MojoGrimoire.Check.TypeCleanup.tracks_callOrder (fingerprint := "12854262664231576626")
A check run with its implicit copies last fails whenever the check does. So the order of a call's checks around the check of its arguments tracks its source.
:::
