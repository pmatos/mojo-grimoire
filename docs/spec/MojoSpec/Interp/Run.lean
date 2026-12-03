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

:::moduleDocs (fingerprint := "9987437481746927629")
:::

:::readable MojoGrimoire.Interp.Outcome (fingerprint := "3429656939002660297")
*Definition: outcomes.* Running a program ends in one of three ways: it is
rejected by the checker, with the first error found; it finishes, with
the lines it printed; or it fails with a run-time error, after printing
some lines.
:::

:::readable MojoGrimoire.Interp.maxDepth MojoGrimoire.Interp.runMain MojoGrimoire.Interp.run (fingerprint := "6540420690607011823")
*Definition: running.* The checker supplies the single elaboration of an accepted program. The interpreter calls `main` on an empty machine with the fuel given,
its steps of evaluation allowed to nest 2,700,000 levels deep unless the
caller allows another depth (#246).
:::
