import VersoManual
import MojoGrimoire.Check.ElaborationDropCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The body of a wrapped call" =>

:::moduleDocs (fingerprint := "4288178215457661947")
:::

A call with its arguments wrapped is checked as its source is, up to the check that ends it. A call of a name with no signature fails in both, but for `len` of one argument.

:::readable MojoGrimoire.Check.TypeCleanup.callError MojoGrimoire.Check.TypeCleanup.callFit MojoGrimoire.Check.TypeCleanup.callRest MojoGrimoire.Check.TypeCleanup.call_place MojoGrimoire.Check.TypeCleanup.call_other (fingerprint := "4369524921160132104")
A call is checked by its first typing, when its first argument is a place, and then by the rest of its checks: the receiver of an in-place method, a call of a variable, and, by the callee's signature, its arguments and the check that ends it, or the error of a name with no signature.
:::

:::readable MojoGrimoire.Check.TypeCleanup.callError_fails MojoGrimoire.Check.TypeCleanup.requireInPlace_keeps MojoGrimoire.Check.TypeCleanup.FinishTracks MojoGrimoire.Check.TypeCleanup.WrapsList.notLen MojoGrimoire.Check.TypeCleanup.tracks_callRest MojoGrimoire.Check.TypeCleanup.call_body (fingerprint := "12416241808394139620")
A call of a name with no signature fails, but for `len` of one argument, and a wrapping of its arguments is one argument only where the source is. The checks before the arguments leave the state as it was. The premise on the check that ends a call relates it at the source and at the wrapping, from what the check of the arguments gives. After its first typing, a call tracks its source when the check that ends it does. So does the whole call, when the two failures of a subscript's first typing agree on the error it tolerates.
:::
