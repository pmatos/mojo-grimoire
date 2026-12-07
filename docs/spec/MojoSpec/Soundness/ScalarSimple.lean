import VersoManual
import MojoGrimoire.Soundness.ScalarSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking and executing simple scalar statements" =>

:::moduleDocs (fingerprint := "3415124882379800642")
:::

:::readable MojoGrimoire.Soundness.CheckedScalarStmt MojoGrimoire.Soundness.CheckedScalarStmt.mode MojoGrimoire.Soundness.CheckedScalarStmt.ofScope (fingerprint := "12514274934184073644")
A valid scalar statement, in either phase of validation, whether or not it is reachable, keeps the phase and the mode of validation, and leaves the code after it reachable exactly when the code before it was and the statement can finish normally. Where ownership is validated, and every function is safe to call with less fuel, it can execute at any budget, subject to resource exhaustion and to an index out of bounds, finishing normally only if the code after it is reachable. When that code is reachable, its resulting scope agrees with the declared bindings and possible assignments.
:::

:::readable MojoGrimoire.Soundness.checkedDeclStmt MojoGrimoire.Soundness.checkedAssignStmt (fingerprint := "16280214100606562395")
Take statements whose expressions are expressions of the fragment of struct parameters. A declaration introduces a fresh ordinary local, named like no struct parameter, a scalar that is no list variable. An assignment fills the existing target. In both cases the expression avoids the function's list variables, and the store satisfies the type and initialization facts of the resulting frame.
:::

:::readable MojoGrimoire.Soundness.checkedListDeclStmt (fingerprint := "17257419757504865857")
A declaration of a list variable, named like no struct parameter, whose elements are such expressions that avoid the list variables, introduces a fresh ordinary local that holds its list, and the store satisfies the type and initialization facts of the resulting frame.
:::

:::readable MojoGrimoire.Soundness.checkedPrintStmt MojoGrimoire.Soundness.checkedPassStmt (fingerprint := "70144843637984047")
For such a print, whose arguments also avoid the function's list variables, the argument checks produce the types needed to print every value. Printing and passing both preserve the existing local bindings.
:::
