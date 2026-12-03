import VersoManual
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the arguments of print" =>

:::moduleDocs (fingerprint := "16559575925155665921")
:::

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks (fingerprint := "16440563752253047487")
A successful check that a builtin name can be called leaves the state unchanged. Visiting scalar print arguments records the current change mark for each and preserves each typing result.
:::

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals (fingerprint := "13492701940789837063")
Only whole-variable operands contribute delayed places to these scalar expressions. Checking those places at their marks preserves the state. The scalar arguments have no literal storage requiring a separate check.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrint (fingerprint := "15004359938193057181")
When the full print statement passes flow checking, each argument has a scalar typing derivation and the checker state is unchanged. This covers an empty argument list as well as a print with several arguments.
:::
