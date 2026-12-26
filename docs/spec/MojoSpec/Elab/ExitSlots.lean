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
MojoGrimoire.Elab.openedBy_exits 17358891310716548906

MojoGrimoire.Elab.scopeAfter_keeps_raising 17734268362844363435

MojoGrimoire.Elab.indexUses_exits 3461005416136527000

MojoGrimoire.Elab.uses_exits 15469482886620348626

MojoGrimoire.Elab.usesList_exits 10825360157169436691

MojoGrimoire.Elab.locSlots_exits 4706597354270762693

MojoGrimoire.Elab.originArgs_exits 327726572105396382

MojoGrimoire.Elab.expandPlace_exits 2104003474552938315

MojoGrimoire.Elab.refPlaces_exits 5018899153196811707

MojoGrimoire.Elab.originPlaces_exits 15859688907153200637

MojoGrimoire.Elab.refSlots_exits 2656947021619570149

MojoGrimoire.Elab.scopeAfter_exits 15759732360926538961

MojoGrimoire.Elab.scopeAfter_keeps_exits 2803247940083462848

MojoGrimoire.Elab.scopeAfter_keeps_returning 7555157470999986256

MojoGrimoire.Elab.pointeeOrigins_exits 3166316562891899995

MojoGrimoire.Elab.namedList_exits 9122406299176992796

MojoGrimoire.Elab.passed_exits 17633515554039914724

MojoGrimoire.Elab.discardUses_exits 112369372225243461
```
