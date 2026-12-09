import VersoManual
import MojoGrimoire.Interp.Run
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Run`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Running a program: readable blocks" =>

:::moduleDocs (fingerprint := "1385421715316656210")
:::

Running a program as Mojo would: validate it, make its destruction
explicit, and call `main`. The outcome is the class of error that rejects
a program, or the lines a run prints and how the run ends. A run is bounded by its fuel and by the depth
of its calls (`maxDepth`), so that every run ends with a result.

:::readable MojoGrimoire.Interp.Outcome (fingerprint := "3429656939002660297")
*Definition: outcomes.* Running a program ends in one of three ways: it is
rejected by validation, with the first error found; it finishes, with
the lines it printed; or it fails with a run-time error, after printing
some lines.
:::

:::readable MojoGrimoire.Interp.execStmt_expr MojoGrimoire.Interp.execStmt_expr_place MojoGrimoire.Interp.execStmt_expr_place_succ MojoGrimoire.Interp.execStmt_expr_transfer MojoGrimoire.Interp.execStmt_expr_other (fingerprint := "17841864816665879148")
*Definition: expression statements.* An expression on a line of its own is
either a place, $`p\,\hat{}` included, which is only located so that nothing
is copied and nothing is moved, or any other expression, which is evaluated
and whose value is destroyed, while a reference that a call returns is left
alone since it belongs to the values it points into. These restatements of
the statement's steps exist for proofs of the model.
:::

:::readable MojoGrimoire.Interp.maxDepth MojoGrimoire.Interp.runMain MojoGrimoire.Interp.run (fingerprint := "6540420690607011823")
*Definition: running.* When a program is accepted, execution uses the same explicit bodies as instantiation. It calls `main` on an empty machine with the fuel given,
its steps of evaluation allowed to nest 2,700,000 levels deep unless the
caller allows another depth.
:::
