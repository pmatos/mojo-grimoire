import VersoManual
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the arguments of print" =>

:::moduleDocs (fingerprint := "5694539868908460551")
:::

Every argument to a valid scalar print statement has an integer or Boolean type.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks (fingerprint := "11353701649626456684")
A successful check that a builtin name can be called changes nothing but the changes it records. Visiting scalar print arguments records a change mark for each and preserves each typing result.
:::

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals MojoGrimoire.Soundness.ScalarStmtCheck.printDrops (fingerprint := "14906380531045508244")
Only whole-variable operands contribute delayed places to these scalar expressions. Checking those places, at any marks, preserves the state. Scalar operands carry neither deferred destruction nor literal storage to validate at load, nor a wrapped literal whose drops die at load.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrint (fingerprint := "10533860439595951359")
In a scope of variables with ordinary names, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, if a print statement whose arguments run no code of a struct and avoid the list variables passes validation, in either phase of validation, whether or not it is reachable, each argument has a scalar type and the validation state is preserved but for the changes its arguments record. This holds for every number of arguments, including zero.
:::
