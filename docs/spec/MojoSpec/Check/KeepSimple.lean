import VersoManual
import MojoGrimoire.Check.KeepSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Simple statements keep the other variables" =>

:::moduleDocs (fingerprint := "7378625526636371746")
:::

The simple statements of plain operands keep steady every variable they do
not write: an expression statement, a `print`, an assignment of a
variable, and, in a function with no origin, a `return`. A declaration with a plain initializer, or a
literal of plain elements, keeps every record before it adds its own.

:::readable MojoGrimoire.Check.Untouched.plainLiteral MojoGrimoire.Check.Untouched.plainInit MojoGrimoire.Check.Untouched.plainExpr_wrongIntLiteral MojoGrimoire.Check.Untouched.plainExpr_listUnknown (fingerprint := "11549529517850519737")
A plain literal is a list literal of a list type with plain elements, and
a plain initializer is absent, plain, or a plain literal. A plain
expression is no list literal, so neither a literal of `Int` elements of
a length other than one nor a literal of unknown type.
:::

:::readable MojoGrimoire.Check.Untouched.Preserves.setAround MojoGrimoire.Check.Untouched.Preserves.discard MojoGrimoire.Check.Untouched.listLiteral_vars MojoGrimoire.Check.Untouched.initKept MojoGrimoire.Check.Untouched.checkInitValue_preserves MojoGrimoire.Check.Untouched.checkDeclInput_vars (fingerprint := "7059007946901416659")
A step run in a changed state that is then set back keeps an observation,
and so does a step whose result is discarded when the step keeps it.
Checking a plain literal keeps the variable records, and so does checking
a plain initializer and the input of a declaration with one.
:::

:::readable MojoGrimoire.Check.Untouched.checkAssign_steady MojoGrimoire.Check.Untouched.checkReturnValue_steady MojoGrimoire.Check.Untouched.locateReads_readonly MojoGrimoire.Check.Untouched.checkSetter_readonly MojoGrimoire.Check.Untouched.checkPrintArg_vars (fingerprint := "1549686146119019444")
Assigning a plain value to a variable keeps steady every other variable.
Returning a plain value keeps steady every variable that it does not
move. Locating the reads of a place, checking a setter and checking a
plain `print` argument keep the variable records.
:::

:::readable MojoGrimoire.Check.Untouched.checkSimple_expr_vars MojoGrimoire.Check.Untouched.checkSimple_print_vars MojoGrimoire.Check.Untouched.checkSimple_ret_steady (fingerprint := "9056498386485491831")
An expression statement and a `print` of plain operands keep every
record. A `return` of a function with no origin keeps steady every
variable that it neither moves nor, as the result of a function that
assigns `self`, writes.
:::
