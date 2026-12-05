import VersoManual
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the arguments of print" =>

:::moduleDocs (fingerprint := "1844815859238238671")
:::

Every argument to a valid scalar print statement has an integer or Boolean type.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks (fingerprint := "16440563752253047487")
A successful check that a builtin name can be called leaves the state unchanged. Visiting scalar print arguments records the current change mark for each and preserves each typing result.
:::

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals (fingerprint := "12301959688299538666")
Only whole-variable operands contribute delayed places to these scalar expressions. Checking those places at their marks preserves the state. Scalar operands carry neither deferred destruction nor literal storage to validate at load.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrint (fingerprint := "9167191796099567474")
In a scope of `Int` and `Bool` variables with ordinary names, each owned or read-only, if a print statement passes validation, in either phase of validation, whether or not it is reachable, each argument has a scalar type and the validation state is preserved. This holds for every number of arguments, including zero.
:::
