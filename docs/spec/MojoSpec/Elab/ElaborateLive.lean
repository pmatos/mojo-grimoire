import VersoManual
import MojoGrimoire.Elab.ElaborateLive
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.ElaborateLive`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Liveness found by the destruction of values: readable blocks" =>

:::moduleDocs
:::

Making destruction explicit finds the slots live before each statement on
its way back through a block, as the liveness analysis does.

:::readable MojoGrimoire.Elab.elabStmtLive_fst MojoGrimoire.Elab.elabBlockLive_fst
*Theorem: the same liveness.* The slots that the explicit form of a
statement finds live before it are those that `liveStmt` gives, and those
that the explicit form of a block finds live on entry are those that
`liveBlock` gives: the same slots, in the same order. So the explicit form
destroys each value where the liveness analysis says it dies.
:::

```pins
MojoGrimoire.Elab.elabStmtLive_fst 4675270311804345698

MojoGrimoire.Elab.elabBlockLive_fst 11440576912014453720
```
