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

:::moduleDocs (fingerprint := "4639656952527577705")
:::

Making destruction explicit finds the slots live before each statement on
its way back through a block. An `if` takes them from the explicit forms of
its branches, a loop computes them once for its body and for the block
around it, and a simple statement takes them from `liveStmt`.

:::readable MojoGrimoire.Elab.elabStmtLive_fst MojoGrimoire.Elab.elabBlockLive_fst (fingerprint := "11921167960755125473")
*Theorem: the same liveness.* The slots that the explicit form of a
statement finds live before it are those that `liveStmt` gives, and those
that the explicit form of a block finds live on entry are those that
`liveBlock` gives: the same slots, in the same order. So an `if` that
takes them from its branches, and a loop that computes them once for its
body and for the block around it, destroy each value where the liveness
analysis says it dies.
:::
