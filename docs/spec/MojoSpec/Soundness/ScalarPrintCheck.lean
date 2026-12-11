import VersoManual
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the arguments of print" =>

:::moduleDocs
:::

A valid print statement in this fragment writes integer and Boolean values and literal text.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks
A successful check that a builtin name can be called changes nothing but the changes it records. Visiting the print arguments records a change mark for each and preserves each result.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrint
Take a scope of variables with ordinary names. Each is a reference of the function or an owned, `read` or `mut` variable. The types are `Int` and `Bool`, lists of either for list variables, and struct types for `read` struct parameters. A print statement may interleave string literals and expressions whose list variables and references occur only where the fragment allows. If validation succeeds, every argument is literal text or has a scalar type. Validation preserves the state except for changes recorded by the arguments. This holds in either phase, even in unreachable code and with any number of arguments, including zero.
:::

```pins
MojoGrimoire.Soundness.ScalarStmtCheck.rejectCalledVar_reads 8041489672601149594

MojoGrimoire.Soundness.ScalarStmtCheck.mapMarks 5344526628781053237

MojoGrimoire.Soundness.checkedScalarPrint 3984722285092678337
```
