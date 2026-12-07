import VersoManual
import MojoGrimoire.Soundness.ScalarSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking and executing simple scalar statements" =>

:::moduleDocs (fingerprint := "13460973815206612482")
:::

:::readable MojoGrimoire.Soundness.CheckedScalarStmt MojoGrimoire.Soundness.CheckedScalarStmt.mode MojoGrimoire.Soundness.CheckedScalarStmt.ofScope (fingerprint := "9333437008241804086")
A valid scalar statement, in either phase of validation, whether or not it is reachable, keeps the phase and the mode of validation, and leaves the code after it reachable exactly when the code before it was and the statement can finish normally. Where ownership is validated, and every function is safe to call with less fuel, it can execute at any budget subject to resource exhaustion, finishing normally only if the code after it is reachable. When that code is reachable, its resulting scope agrees with the declared bindings and possible assignments.
:::

:::readable MojoGrimoire.Soundness.checkedDeclStmt MojoGrimoire.Soundness.checkedAssignStmt (fingerprint := "1569253813081868990")
Take statements none of whose calls runs code of a struct. A declaration introduces a fresh ordinary local. An assignment fills the existing target. In both cases the store satisfies the type and initialization facts of the resulting frame.
:::

:::readable MojoGrimoire.Soundness.checkedPrintStmt MojoGrimoire.Soundness.checkedPassStmt (fingerprint := "9349302214181668714")
For such a print, the argument checks produce the types needed to print every value. Printing and passing both preserve the existing local bindings.
:::
