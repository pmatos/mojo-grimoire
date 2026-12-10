import VersoManual
import MojoGrimoire.Check.ElaborationWrapsElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapping lemmas after elaboration" =>

:::moduleDocs (fingerprint := "3693403076019885858")
:::

The wrapping lemmas that the proof uses. A free expression, a list of
operands and a place wrap themselves; an operand sits in its second wrapper
only when there is something to release once it is done; an assigned index
that is a bare place releases the slots whose last use it is before the
value, in a single wrapper; and every free expression is wrapped.

:::readable MojoGrimoire.Check.TypeCleanup.wraps_refl MojoGrimoire.Check.TypeCleanup.wrapsList_refl MojoGrimoire.Check.TypeCleanup.wrapsPlace_refl MojoGrimoire.Check.TypeCleanup.inner_wraps (fingerprint := "9200761863201630993")
An expression, a list or a place free of releases wraps itself: each operation sits inside a release with nothing to release, which is no wrapper at all. An operand, followed by a second wrapper only when there is something to release once it is done, is an inner operand.
:::

:::readable MojoGrimoire.Check.TypeCleanup.elabExpr_wraps MojoGrimoire.Check.TypeCleanup.elabOps_wraps MojoGrimoire.Check.TypeCleanup.elabLate_wraps MojoGrimoire.Check.TypeCleanup.elabPlace_wraps (fingerprint := "10783420689525242074")
The second pass wraps an expression free of releases, whatever it is given as live afterwards and at the top of a statement or not; it wraps each operand of a list, each subscript read late, each literal built once its operation reads its operands, and each place, whether or not the releases after its last index are deferred. A constant operation gets no releases, and an index gets a second wrapper only for the hidden cells made inside it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.placeDrops_wraps MojoGrimoire.Check.TypeCleanup.IndexHeld.placeDrops MojoGrimoire.Check.TypeCleanup.indexEarly_wraps MojoGrimoire.Check.TypeCleanup.indexExpr_wraps MojoGrimoire.Check.TypeCleanup.indexExpr_held (fingerprint := "17136284787265251397")
*Lemma: the assigned index's wrapper.* A place read with its early releases wraps it in a single wrapper, which is never the second wrapper, so no index holds a hidden cell there; the index expression carries that wrapper, and the second wrapper for hidden cells only when the setter does not defer its index.
:::
