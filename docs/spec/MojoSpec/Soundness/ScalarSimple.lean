import VersoManual
import MojoGrimoire.Soundness.ScalarSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking and executing simple scalar statements" =>

:::moduleDocs (fingerprint := "5368641530979799141")
:::

:::readable MojoGrimoire.Soundness.CheckedScalarStmt MojoGrimoire.Soundness.CheckedScalarStmt.ofScope (fingerprint := "3553294876142921247")
The result of checking a scalar statement includes execution at every budget, its possible assignments, the layout of its output scope, and preservation of the live flag and flow phase. A statement that declares no variable retains the existing scalar names and types.
:::

:::readable MojoGrimoire.Soundness.checkedDeclStmt MojoGrimoire.Soundness.checkedAssignStmt (fingerprint := "6964406229847300585")
A successful declaration introduces one fresh, ordinary local. A successful assignment fills its existing target. In both cases the interpreter's new frame satisfies the information recorded by the checker.
:::

:::readable MojoGrimoire.Soundness.checkedPrintStmt MojoGrimoire.Soundness.checkedPassStmt (fingerprint := "3126015733584936651")
The argument checks of a print produce the types needed to print every value. Printing and passing both preserve the existing local bindings.
:::
