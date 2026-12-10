import VersoManual
import MojoGrimoire.Check.KeepExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Plain expressions keep the variables" =>

:::moduleDocs (fingerprint := "17759040106650129044")
:::

Checking a plain expression keeps every variable record, whatever the
state and the program: as a value or by reference, as an argument, as an
index and as the operand whose type a comparison reads. So does checking
the indices of a plain place, and plain arguments.

:::readable MojoGrimoire.Check.Untouched.checkIndices_vars MojoGrimoire.Check.Untouched.PlaceKept MojoGrimoire.Check.Untouched.ExprKept MojoGrimoire.Check.Untouched.ArgsKept MojoGrimoire.Check.Untouched.operandKept (fingerprint := "15261884585684301317")
The indices of a place keep the variable records when their checks do.
What a place keeps is its typing and the checks of its indices; what an
expression keeps is its check in each mode, its check as an argument, its
typing, its check as an index, and the indices of the place it is; what
arguments keep is their typing, their checks, their checks as `print`
arguments, and what each of them keeps. A plain operand that is no place
keeps all of this once its check and its typing do.
:::

:::readable MojoGrimoire.Check.Untouched.placeKept MojoGrimoire.Check.Untouched.exprKept MojoGrimoire.Check.Untouched.argsKept (fingerprint := "7732062320318090134")
Each plain place, expression and argument list keeps the variable records
in every use.
:::
