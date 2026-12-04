import VersoManual
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the arguments of print" =>

:::moduleDocs (fingerprint := "4570807134638905633")
:::

Every argument to a reachable, valid scalar print statement has an integer or Boolean type.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks (fingerprint := "16440563752253047487")
A successful check that a builtin name can be called leaves the state unchanged. Visiting scalar print arguments records the current change mark for each and preserves each typing result.
:::

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals (fingerprint := "6021466923418632958")
Only whole-variable operands contribute delayed places to these scalar expressions. Checking those places at their marks preserves the state. Scalar operands carry neither deferred destruction nor literal storage to validate at load.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrint (fingerprint := "8921753487763255656")
If a reachable print statement passes flow validation, each argument has a scalar type and the validation state is preserved. This holds for every number of arguments, including zero.
:::
