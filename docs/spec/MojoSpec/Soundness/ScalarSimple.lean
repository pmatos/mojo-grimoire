import VersoManual
import MojoGrimoire.Soundness.ScalarSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking and executing simple scalar statements" =>

:::moduleDocs (fingerprint := "5368641530979799141")
:::

A simple scalar statement either extends the current scope by one declaration or preserves its list of local names.

:::readable MojoGrimoire.Soundness.CheckedScalarStmt MojoGrimoire.Soundness.CheckedScalarStmt.ofScope (fingerprint := "3553294876142921247")
A valid scalar statement can execute at any budget subject to resource exhaustion. Its resulting scope agrees with the declared bindings and possible assignments. Reachability and the phase of validation are preserved.
:::

:::readable MojoGrimoire.Soundness.checkedDeclStmt MojoGrimoire.Soundness.checkedAssignStmt (fingerprint := "6964406229847300585")
A declaration introduces a fresh ordinary local. An assignment fills the existing target. In both cases the store satisfies the type and initialization facts of the resulting frame.
:::

:::readable MojoGrimoire.Soundness.checkedPrintStmt MojoGrimoire.Soundness.checkedPassStmt (fingerprint := "3126015733584936651")
The argument checks of a print produce the types needed to print every value. Printing and passing both preserve the existing local bindings.
:::
