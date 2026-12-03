import VersoManual
import MojoGrimoire.Soundness.ScalarControl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of scalar branches and loops" =>

:::moduleDocs (fingerprint := "51046992875410157")
:::

:::readable MojoGrimoire.Soundness.RunsScope MojoGrimoire.Soundness.RunsBlock.scoped (fingerprint := "10868703546975593203")
When execution returns from a nested block its declarations leave scope. The outer environment keeps the assignments made there. The checking description may forget initialization facts at the join.
:::

:::readable MojoGrimoire.Soundness.scalarCondition MojoGrimoire.Soundness.RunsStmt.branch (fingerprint := "6738901033483527616")
A checked scalar condition produces a Boolean on success. Whichever branch runs supplies the shared postcondition on the outer frame.
:::

:::readable MojoGrimoire.Soundness.execScalarWhile MojoGrimoire.Soundness.RunsStmt.loop (fingerprint := "6858553253754914658")
A loop tests its condition at its current fuel, runs the body in a fresh scope when true, and reestablishes the head invariant for its next iteration. Induction on remaining fuel covers any number of iterations and resource exhaustion.
:::
