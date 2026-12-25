import VersoManual
import MojoGrimoire.Elab.ExitSlots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.ExitSlots`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Slots in scope at a loop exit: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.indexUses_exits MojoGrimoire.Elab.uses_exits MojoGrimoire.Elab.usesList_exits MojoGrimoire.Elab.locSlots_exits MojoGrimoire.Elab.originArgs_exits
*Theorem.* Changing which slots are live at the destinations of `break`
and `continue` leaves the slots an expression uses unchanged. This holds
for indices and argument lists as well. A place or a reference result
still points into the same slots.
:::

:::readable MojoGrimoire.Elab.expandPlace_exits MojoGrimoire.Elab.pointeeOrigins_exits MojoGrimoire.Elab.openedBy_exits MojoGrimoire.Elab.refPlaces_exits MojoGrimoire.Elab.originPlaces_exits MojoGrimoire.Elab.refSlots_exits MojoGrimoire.Elab.scopeAfter_exits MojoGrimoire.Elab.scopeAfter_keeps_exits MojoGrimoire.Elab.scopeAfter_keeps_raising MojoGrimoire.Elab.scopeAfter_keeps_returning
*Theorem.* The origins of a reference, those of the target of a pointer, those that
an argument gives for an origin parameter and the places that they may name are independent of where the surrounding loop exits. A declaration can
therefore extend the scope with the same bindings before the live slots
at either destination are known. It passes the destinations, and where
an error or a `return` goes, unchanged to the rest of the block.
:::

```pins
MojoGrimoire.Elab.openedBy_exits 13428817234114250151

MojoGrimoire.Elab.scopeAfter_keeps_raising 17734268362844363435

MojoGrimoire.Elab.indexUses_exits 4696473767783790281

MojoGrimoire.Elab.uses_exits 8830491044282434399

MojoGrimoire.Elab.usesList_exits 3215085661527409042

MojoGrimoire.Elab.locSlots_exits 6474796022295333306

MojoGrimoire.Elab.originArgs_exits 16362903403773320832

MojoGrimoire.Elab.expandPlace_exits 13934190783458803812

MojoGrimoire.Elab.refPlaces_exits 16894387911803670680

MojoGrimoire.Elab.originPlaces_exits 10853824055631883963

MojoGrimoire.Elab.refSlots_exits 5073434717412492981

MojoGrimoire.Elab.scopeAfter_exits 12148886231777893215

MojoGrimoire.Elab.scopeAfter_keeps_exits 2803247940083462848

MojoGrimoire.Elab.scopeAfter_keeps_returning 7555157470999986256

MojoGrimoire.Elab.pointeeOrigins_exits 17444166479022121800
```
