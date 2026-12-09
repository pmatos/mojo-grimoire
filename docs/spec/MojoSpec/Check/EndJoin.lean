import VersoManual
import MojoGrimoire.Check.EndJoin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.EndJoin`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Ending after a join: readable blocks" =>

:::moduleDocs (fingerprint := "758260206540203732")
:::

:::readable MojoGrimoire.Check.Widens (fingerprint := "4004554348888184628")
One record widens another when each of its uninitialized parts and parts that may hold a value is at or above one of the other’s, and its moved, touched and built parts include the other’s.
:::

:::readable MojoGrimoire.Check.partsWithin_eq_nil_iff MojoGrimoire.Check.partlyBuilt_eq_true_iff MojoGrimoire.Check.cannotEnd_eq_true_iff (fingerprint := "7410627024092639745")
The tests that keep a variable from ending, each spelled out as a condition on parts: a field rebuilt below the depth that counts, a field moved out while something is held, a part touched above a moved part, and a variable partly built, either a part uninitialized while a different part may hold a value and does not hold it all, or a piece with a part that may hold a value and no uninitialized part at or above it.
:::

:::readable MojoGrimoire.Check.initialized_widens MojoGrimoire.Check.take_of_prefix MojoGrimoire.Check.take_prefix_take MojoGrimoire.Check.drop_prefix_drop (fingerprint := "9024234358926229508")
A part that is not initialized stays so in a record whose parts are at or above. Cutting two paths, one at or above the other, at the same depth keeps that order.
:::

:::readable MojoGrimoire.Check.cannotEnd_widens_at MojoGrimoire.Check.cannotEnd_widens_pair MojoGrimoire.Check.cannotEnd_widens (fingerprint := "12738668130875710770")
A record with linked marks that may not end gives a wider record that may not end either. Every test but one keeps failing as the record widens. For a part uninitialized and a different part that may hold a value, the wider record may fold both into an ancestor; the linked marks then give a piece or a move between the ancestor and the two parts, and the wider record fails the test of a piece, of a field moved out, or of a pair of parts deeper down.
:::
