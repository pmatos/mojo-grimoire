import VersoManual
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the arguments of print" =>

:::moduleDocs (fingerprint := "12369434724432299097")
:::

Every argument to a valid scalar print statement has an integer or Boolean type.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks (fingerprint := "11353701649626456684")
A successful check that a builtin name can be called changes nothing but the changes it records. Visiting scalar print arguments records a change mark for each and preserves each typing result.
:::

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals MojoGrimoire.Soundness.ScalarStmtCheck.printDrops (fingerprint := "14933688350717258688")
Only variables and field reads contribute delayed places to the arguments of a print. Checking those places, at any marks, preserves the state. The arguments carry neither deferred destruction nor literal storage to validate at load, nor a wrapped literal whose drops die at load (`printDrops`).
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrint (fingerprint := "17730480626678259977")
In a scope of variables with ordinary names, each owned, `read` or `mut`, each an `Int` or a `Bool`, a list of either when the function's list variables name it, or a struct when it is one of the function's struct parameters, which are `read`, if a print statement whose arguments are expressions of the fragment that avoid the list variables passes validation, in either phase of validation, whether or not it is reachable, each argument has a scalar type and the validation state is preserved but for the changes its arguments record. This holds for every number of arguments, including zero.
:::
