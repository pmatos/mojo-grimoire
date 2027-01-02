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

:::readable MojoGrimoire.Elab.indexUses_exits MojoGrimoire.Elab.uses_exits MojoGrimoire.Elab.usesList_exits MojoGrimoire.Elab.namedList_exits MojoGrimoire.Elab.passed_exits MojoGrimoire.Elab.discardUses_exits MojoGrimoire.Elab.locSlots_exits MojoGrimoire.Elab.originArgs_exits
*Theorem.* Changing which slots are live at the destinations of `break`
and `continue` leaves the slots an expression uses unchanged. This holds
for indices and argument lists as well, for what a call given a pointer to any origin uses besides,
and for `_ = e`. A place or a reference result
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
MojoGrimoire.Elab.openedBy_exits 6346788183542375232

MojoGrimoire.Elab.scopeAfter_keeps_raising 17734268362844363435

MojoGrimoire.Elab.indexUses_exits 1640761062356020336

MojoGrimoire.Elab.uses_exits 8345612864437322764

MojoGrimoire.Elab.usesList_exits 10454969360141600619

MojoGrimoire.Elab.locSlots_exits 5788956755667842087

MojoGrimoire.Elab.originArgs_exits 1636523396848748286

MojoGrimoire.Elab.expandPlace_exits 3345893105515391642

MojoGrimoire.Elab.refPlaces_exits 15280561437048809583

MojoGrimoire.Elab.originPlaces_exits 10401577458558753435

MojoGrimoire.Elab.refSlots_exits 5981024953538822145

MojoGrimoire.Elab.scopeAfter_exits 2562311058398766043

MojoGrimoire.Elab.scopeAfter_keeps_exits 2803247940083462848

MojoGrimoire.Elab.scopeAfter_keeps_returning 7555157470999986256

MojoGrimoire.Elab.pointeeOrigins_exits 2563931190898600725

MojoGrimoire.Elab.namedList_exits 5297966210594530593

MojoGrimoire.Elab.passed_exits 6181108459042269478

MojoGrimoire.Elab.discardUses_exits 1502262575071450035
```
