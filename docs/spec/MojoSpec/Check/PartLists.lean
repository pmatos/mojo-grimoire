import VersoManual
import MojoGrimoire.Check.PartLists
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.PartLists`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Lists of parts: readable blocks" =>

:::moduleDocs (fingerprint := "9560899314212552000")
:::

:::readable MojoGrimoire.Check.Apart MojoGrimoire.Check.isPrefixOf_eq_false_iff MojoGrimoire.Check.mem_union MojoGrimoire.Check.initialized_eq_false_iff (fingerprint := "16920826508223626965")
Two parts are apart when neither is at or above the other. A part is in the union of two lists when it is in either. A part is not initialized when an uninitialized part is at or above it, or below it.
:::

:::readable MojoGrimoire.Check.mem_uninitialize MojoGrimoire.Check.prefix_uninitialize (fingerprint := "3097083177664251984")
Marking a part uninitialized adds at most that part to the list. The parts at or above a given part are then the earlier ones, or the marked part when it is at or above it.
:::

:::readable MojoGrimoire.Check.prefix_join MojoGrimoire.Check.mem_joinUninit MojoGrimoire.Check.joinUninit_covers_left MojoGrimoire.Check.joinUninit_covers_right (fingerprint := "11316111909674929258")
After a join of two lists, a part has a part at or above it exactly when it has one in either list; each part of the join comes from one of them, and each part of either list has a part of the join at or above it.
:::

:::readable MojoGrimoire.Check.uninitialize_apart MojoGrimoire.Check.joinUninit_apart MojoGrimoire.Check.apart_split (fingerprint := "14770844703832681340")
Marking a part uninitialized and joining lists keep the parts of a list apart. Two parts apart from each other share a common part above them, below which they take different fields.
:::
