import VersoManual
import MojoGrimoire.Soundness.ScalarSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking and executing simple scalar statements" =>

:::moduleDocs (fingerprint := "15163558845509268964")
:::

:::readable MojoGrimoire.Soundness.CheckedScalarStmt MojoGrimoire.Soundness.CheckedScalarStmt.ofScope (fingerprint := "3553294876142921247")
When every function is safe to call with less fuel, a reachable, valid scalar statement can execute at any budget subject to resource exhaustion. Its resulting scope agrees with the declared bindings and possible assignments. Reachability and the phase of validation are preserved.
:::

:::readable MojoGrimoire.Soundness.checkedDeclStmt MojoGrimoire.Soundness.checkedAssignStmt (fingerprint := "7843767399853434873")
A declaration introduces a fresh ordinary local. An assignment fills the existing target. In both cases the store satisfies the type and initialization facts of the resulting frame.
:::

:::readable MojoGrimoire.Soundness.checkedPrintStmt MojoGrimoire.Soundness.checkedPassStmt (fingerprint := "15206181485521835642")
The argument checks of a print produce the types needed to print every value. Printing and passing both preserve the existing local bindings.
:::
