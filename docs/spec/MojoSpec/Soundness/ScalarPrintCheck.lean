import VersoManual
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the arguments of print" =>

:::moduleDocs
:::

Every argument to a valid scalar print statement has an integer or Boolean type.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks
A successful check that a builtin name can be called changes nothing but the changes it records. Visiting scalar print arguments records a change mark for each and preserves each typing result.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrint
In a scope of variables with ordinary names, each a reference of the function or owned, `read` or `mut`, each an `Int` or a `Bool`, a list of either when the function's list variables name it, or a struct when it is one of the function's struct parameters, which are `read`, if a print statement whose arguments are expressions of the fragment that use list variables and references only where the fragment allows passes validation, in either phase of validation, whether or not it is reachable, each argument has a scalar type and the validation state is preserved but for the changes its arguments record. This holds for every number of arguments, including zero.
:::

```pins
MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads 8041489672601149594

MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks 5344526628781053237

MojoGrimoire.Soundness.checkedScalarPrint 14859574628232244190
```
