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

:::readable MojoGrimoire.Elab.expandPlace_exits MojoGrimoire.Elab.refPlaces_exits MojoGrimoire.Elab.originPlaces_exits MojoGrimoire.Elab.refSlots_exits MojoGrimoire.Elab.scopeAfter_exits MojoGrimoire.Elab.scopeAfter_keeps_exits
*Theorem.* The origins of a reference and the places it may name
are independent of where the surrounding loop exits. A declaration can
therefore extend the scope with the same bindings before the live slots
at either destination are known. It passes both destinations unchanged
to the rest of the block.
:::

```pins
MojoGrimoire.Elab.indexUses_exits 14003953017047942583

MojoGrimoire.Elab.uses_exits 10175977013567913618

MojoGrimoire.Elab.usesList_exits 9896984594946947163

MojoGrimoire.Elab.locSlots_exits 6821862624725789197

MojoGrimoire.Elab.originArgs_exits 2493746234409300206

MojoGrimoire.Elab.expandPlace_exits 11215063161252401002

MojoGrimoire.Elab.refPlaces_exits 8985893734983439055

MojoGrimoire.Elab.originPlaces_exits 5323842895959419675

MojoGrimoire.Elab.refSlots_exits 5652964059070732106

MojoGrimoire.Elab.scopeAfter_exits 14613912922498362640

MojoGrimoire.Elab.scopeAfter_keeps_exits 14258321560314800270
```
