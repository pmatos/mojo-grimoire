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
MojoGrimoire.Elab.openedBy_exits 4359151379666908733

MojoGrimoire.Elab.scopeAfter_keeps_raising 17734268362844363435

MojoGrimoire.Elab.indexUses_exits 13375786883874687780

MojoGrimoire.Elab.uses_exits 4070288226211990784

MojoGrimoire.Elab.usesList_exits 2418632227818575198

MojoGrimoire.Elab.locSlots_exits 15627989209785864349

MojoGrimoire.Elab.originArgs_exits 916235660790551267

MojoGrimoire.Elab.expandPlace_exits 8442710919623955078

MojoGrimoire.Elab.refPlaces_exits 15169427059755047561

MojoGrimoire.Elab.originPlaces_exits 2212807103180796099

MojoGrimoire.Elab.refSlots_exits 14067640652676167477

MojoGrimoire.Elab.scopeAfter_exits 8310149752654653175

MojoGrimoire.Elab.scopeAfter_keeps_exits 2803247940083462848

MojoGrimoire.Elab.scopeAfter_keeps_returning 7555157470999986256

MojoGrimoire.Elab.pointeeOrigins_exits 13376018547131327725
```
