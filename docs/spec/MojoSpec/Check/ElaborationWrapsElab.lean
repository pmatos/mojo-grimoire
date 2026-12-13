import VersoManual
import MojoGrimoire.Check.ElaborationWrapsElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapping lemmas after elaboration" =>

:::moduleDocs
:::

The wrapping lemmas that the proof uses. A free expression, a list of
operands and a place wrap themselves; an operand sits in its second wrapper
only when there is something to release once it is done; an assigned index
that is a bare place releases the slots whose last use it is before the
value, in a single wrapper; and every free expression is wrapped.

:::readable MojoGrimoire.Check.TypeCleanup.wraps_refl MojoGrimoire.Check.TypeCleanup.wrapsList_refl MojoGrimoire.Check.TypeCleanup.wrapsPlace_refl MojoGrimoire.Check.TypeCleanup.inner_wraps
An expression, a list or a place free of releases wraps itself: each operation sits inside a release with nothing to release, which is no wrapper at all. An operand, followed by a second wrapper only when there is something to release once it is done, is an inner operand.
:::

:::readable MojoGrimoire.Check.TypeCleanup.elabExpr_wraps MojoGrimoire.Check.TypeCleanup.elabOps_wraps MojoGrimoire.Check.TypeCleanup.elabLate_wraps MojoGrimoire.Check.TypeCleanup.elabPlace_wraps
The second pass wraps an expression free of releases, whatever it is given as live afterwards and at the top of a statement or not; it wraps each operand of a list, each subscript read late, each literal built once its operation reads its operands, and each place, whether or not the releases after its last index are deferred. Releases passed from a call to a getter after an earlier copy preserve this shape. A constant operation gets no releases, and an index gets a second wrapper only for the hidden cells made inside it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.placeDrops_wraps MojoGrimoire.Check.TypeCleanup.IndexHeld.placeDrops MojoGrimoire.Check.TypeCleanup.indexEarly_wraps MojoGrimoire.Check.TypeCleanup.indexExpr_wraps MojoGrimoire.Check.TypeCleanup.indexExpr_held
*Lemma: the assigned index's wrapper.* A place read with its early releases wraps it in a single wrapper, which is never the second wrapper, so no index holds a hidden cell there; the index expression carries that wrapper, and the second wrapper for hidden cells only when the setter does not defer its index.
:::

```pins
MojoGrimoire.Check.TypeCleanup.wraps_refl 9467988710875437288

MojoGrimoire.Check.TypeCleanup.wrapsList_refl 3450172808796033330

MojoGrimoire.Check.TypeCleanup.wrapsPlace_refl 14702056024985526659

MojoGrimoire.Check.TypeCleanup.inner_wraps 7777059543494336083

MojoGrimoire.Check.TypeCleanup.elabExpr_wraps 9175570124903843672

MojoGrimoire.Check.TypeCleanup.elabOps_wraps 1742363632430762163

MojoGrimoire.Check.TypeCleanup.elabLate_wraps 279061963779501783

MojoGrimoire.Check.TypeCleanup.elabPlace_wraps 10516416066693517676

MojoGrimoire.Check.TypeCleanup.placeDrops_wraps 986239692467078468

MojoGrimoire.Check.TypeCleanup.IndexHeld.placeDrops 4170385855071874774

MojoGrimoire.Check.TypeCleanup.indexEarly_wraps 9467896062264985892

MojoGrimoire.Check.TypeCleanup.indexExpr_wraps 16636038104172860298

MojoGrimoire.Check.TypeCleanup.indexExpr_held 3986653276580637249
```
