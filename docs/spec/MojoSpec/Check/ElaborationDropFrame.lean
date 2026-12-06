import VersoManual
import MojoGrimoire.Check.ElaborationDropFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The frame of the second-pass induction" =>

:::moduleDocs (fingerprint := "9038330145172876071")
:::

The second pass of the explicit form wraps operations in releases and adds no binding. A source check of an expression runs in one state, and the check of a wrapping of it in another, which has the same shape, is quiet and outside instantiation, and can destroy every place that a wrapper releases. The wrapped check follows the source check when whatever the source gives, the wrapped one gives too, in a state of the same shape that keeps the bindings, the reachability, the phase and the setting of every check of the state it started from.

:::readable MojoGrimoire.Check.TypeCleanup.Same.symm MojoGrimoire.Check.TypeCleanup.Same.across (fingerprint := "10193789246373170260")
Two states of the same shape are so either way round, and stay so when each takes a step that keeps its own shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Frame MojoGrimoire.Check.TypeCleanup.Frame.refl MojoGrimoire.Check.TypeCleanup.Frame.trans MojoGrimoire.Check.TypeCleanup.Same.frame MojoGrimoire.Check.TypeCleanup.Frame.silent MojoGrimoire.Check.TypeCleanup.Frame.phase MojoGrimoire.Check.TypeCleanup.Frame.extends (fingerprint := "5207630378196628659")
*Definition: the frame of a state.* A state keeps the frame of another when its bindings have the same names, declared types and access modes, position by position, and it has the same reachability, phase and setting of every check. Keeping the frame is reflexive and transitive, follows from having the same shape, and keeps a state quiet, outside instantiation, and every visible declaration.
:::

:::readable MojoGrimoire.Check.TypeCleanup.releasesIn MojoGrimoire.Check.TypeCleanup.releasesPlace MojoGrimoire.Check.TypeCleanup.releasesList MojoGrimoire.Check.TypeCleanup.releases_withDropsOf (fingerprint := "17272393089526520681")
*Definition: the places a wrapping releases.* The places that the wrappers of an expression release are those of each wrapper, before its call, early after it and after it, and those of its operands and of the indices of its places. Wrapping an operation adds its own releases in front of its operation's.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Start MojoGrimoire.Check.TypeCleanup.Start.next MojoGrimoire.Check.TypeCleanup.Start.sub (fingerprint := "391340154247489247")
*Definition: a start.* A state is a start of the check of a wrapping, against the state of the source check, when the two have the same shape, it is quiet and outside instantiation, and every place in a given list is destructible in it. A start carries over to any later pair of states of the same shape whose second keeps its frame, and to any part of the list.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Follows MojoGrimoire.Check.TypeCleanup.Follows.bind MojoGrimoire.Check.TypeCleanup.Follows.pure MojoGrimoire.Check.TypeCleanup.Follows.keeps MojoGrimoire.Check.TypeCleanup.Follows.reads MojoGrimoire.Check.TypeCleanup.Follows.discard (fingerprint := "5522977747783502201")
*Definition: following a check.* A check follows another from two states when, whenever the other succeeds from the first state, it succeeds from the second with a related value, in a state of the same shape as the other's that keeps the frame of the second. Following composes along a sequence of checks. Returning related values follows; so do two checks that each keep the shape of their own state and give the same value, and in particular two reads. Discarding the value keeps following.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Wraps.strip MojoGrimoire.Check.TypeCleanup.WrapsInner.strip MojoGrimoire.Check.TypeCleanup.WrapsList.strip MojoGrimoire.Check.TypeCleanup.WrapsPlace.strip (fingerprint := "6830834811902788956")
A wrapping, an inner operand, a list of operands and a place are what they wrap once every release and every filled cell in them is erased.
:::
