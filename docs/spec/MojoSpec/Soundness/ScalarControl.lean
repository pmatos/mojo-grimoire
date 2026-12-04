import VersoManual
import MojoGrimoire.Soundness.ScalarControl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of scalar branches and loops" =>

:::moduleDocs (fingerprint := "4130561063490697891")
:::

A branch executes the chosen arm. A while loop enters a fresh scope on each iteration and tests its condition again after the scope exits.

:::readable MojoGrimoire.Soundness.RunsScope MojoGrimoire.Soundness.RunsBlock.scoped (fingerprint := "1934939540617947454")
When every function is safe to call with less fuel, a nested block runs and its declarations leave scope when it ends. The outer cells retain the assignments made there, and no cell that the outer variables do not name changes. A join retains only the definite-initialization facts that hold on both paths.
:::

:::readable MojoGrimoire.Soundness.scalarCondition MojoGrimoire.Soundness.RunsStmt.branch (fingerprint := "6738901033483527616")
A checked scalar condition produces a Boolean on success. Whichever branch runs supplies the shared postcondition on the outer frame.
:::

:::readable MojoGrimoire.Soundness.execScalarWhile MojoGrimoire.Soundness.RunsStmt.loop (fingerprint := "1691549461050226837")
A loop tests its condition with the current fuel. When the result is true, the body runs in a fresh scope and restores the head invariant for the next iteration. This applies to every number of iterations and includes resource exhaustion. Each iteration changes no cell that the outer variables do not name.
:::
