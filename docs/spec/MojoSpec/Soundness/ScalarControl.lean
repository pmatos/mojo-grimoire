import VersoManual
import MojoGrimoire.Soundness.ScalarControl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of scalar branches and loops" =>

:::moduleDocs (fingerprint := "3688945247462138240")
:::

A branch executes the chosen arm. A while loop enters a fresh scope on each iteration and tests its condition again after the scope exits.

:::readable MojoGrimoire.Soundness.RunsScope MojoGrimoire.Soundness.RunsBlock.scoped MojoGrimoire.Soundness.RunsScope.dead (fingerprint := "17154570379624790242")
When every function is safe to call with less fuel, a nested block runs and its declarations leave scope when it ends. The outer cells retain the assignments made there, and no cell that the outer variables do not name changes. A join retains only the definite-initialization facts that hold on both paths. A `return` inside the block leaves it with a value of the result type. A block that cannot finish normally satisfies every description of its end.
:::

:::readable MojoGrimoire.Soundness.scalarCondition MojoGrimoire.Soundness.RunsStmt.branch (fingerprint := "13271518325470459426")
A checked scalar condition produces a Boolean on success. Whichever branch runs supplies the shared postcondition on the outer frame. The branch statement can finish only if one of its branches can.
:::

:::readable MojoGrimoire.Soundness.execScalarWhile MojoGrimoire.Soundness.RunsStmt.loop (fingerprint := "3271762048392439596")
A loop tests its condition with the current fuel. When the result is true, the body runs in a fresh scope and restores the head invariant for the next iteration. This applies to every number of iterations and includes resource exhaustion. Each iteration changes no cell that the outer variables do not name, and a `return` from the body leaves the loop with it.
:::
