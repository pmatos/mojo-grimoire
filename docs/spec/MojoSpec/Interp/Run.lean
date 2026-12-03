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

:::moduleDocs (fingerprint := "4660311993842403516")
:::

Running a program as the compiler would: check it, elaborate it, and call
`main`. The outcome is what the conformance suite compares with the
compiler's: the class of error that rejects a program, or the lines a run
prints and how the run ends. A run is bounded by its fuel and by the depth
of its calls (`maxDepth`), so that every run ends with a result.

:::readable MojoGrimoire.Interp.Outcome (fingerprint := "3429656939002660297")
*Definition: outcomes.* Running a program ends in one of three ways: it is
rejected by the checker, with the first error found; it finishes, with
the lines it printed; or it fails with a run-time error, after printing
some lines.
:::

:::readable MojoGrimoire.Interp.maxDepth MojoGrimoire.Interp.runMain MojoGrimoire.Interp.run (fingerprint := "10193766868488636370")
*Definition: running.* A program is checked; if it is accepted, it is
elaborated, and `main` is called on an empty machine with the fuel given,
its steps of evaluation allowed to nest 2,700,000 levels deep unless the
caller allows another depth (#246).
:::
