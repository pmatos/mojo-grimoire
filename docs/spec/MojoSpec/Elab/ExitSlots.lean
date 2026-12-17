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
MojoGrimoire.Elab.indexUses_exits 8705989141062556277

MojoGrimoire.Elab.uses_exits 8248626744379337607

MojoGrimoire.Elab.usesList_exits 4818312097560542371

MojoGrimoire.Elab.locSlots_exits 2410250474650378965

MojoGrimoire.Elab.originArgs_exits 14575984970166438485

MojoGrimoire.Elab.expandPlace_exits 14347265418809045304

MojoGrimoire.Elab.refPlaces_exits 13771892023977715544

MojoGrimoire.Elab.originPlaces_exits 4430003875965409170

MojoGrimoire.Elab.refSlots_exits 18182135729846373421

MojoGrimoire.Elab.scopeAfter_exits 4644151444437160711

MojoGrimoire.Elab.scopeAfter_keeps_exits 14258321560314800270
```
