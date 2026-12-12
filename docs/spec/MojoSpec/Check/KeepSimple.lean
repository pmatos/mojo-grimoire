import VersoManual
import MojoGrimoire.Check.KeepSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Simple statements keep the other variables" =>

:::moduleDocs
:::

The simple statements of plain operands keep steady every variable they do
not write: an expression statement, a `print`, an assignment of a
variable, and, in a function with no origin, a `return`. A declaration with a plain initializer, or a
literal of plain elements, keeps every record before it adds its own.

:::readable MojoGrimoire.Check.Untouched.plainLiteral MojoGrimoire.Check.Untouched.plainInit MojoGrimoire.Check.Untouched.plainExpr_wrongIntLiteral MojoGrimoire.Check.Untouched.plainExpr_listUnknown
A plain literal is a list literal of a list type with plain elements, and
a plain initializer is absent, plain, or a plain literal. A plain
expression is no list literal, so neither a literal of `Int` elements of
a length other than one nor a literal of unknown type.
:::

:::readable MojoGrimoire.Check.Untouched.Preserves.setAround MojoGrimoire.Check.Untouched.Preserves.discard MojoGrimoire.Check.Untouched.listLiteral_vars MojoGrimoire.Check.Untouched.initKept MojoGrimoire.Check.Untouched.valueAt_preserves MojoGrimoire.Check.Untouched.checkInitValue_preserves MojoGrimoire.Check.Untouched.checkDeclInput_vars MojoGrimoire.Check.Untouched.checkDiscardDecl_vars
A step run in a changed state that is then set back keeps an observation,
and so does a step whose result is discarded when the step keeps it.
Checking a plain literal keeps the variable records, and so does checking
a plain initializer and the input of a declaration with one, and a typed
discard with a plain value or none.
:::

:::readable MojoGrimoire.Check.Untouched.checkAssign_steady MojoGrimoire.Check.Untouched.checkReturnValue_steady MojoGrimoire.Check.Untouched.locateReads_readonly MojoGrimoire.Check.Untouched.checkSetter_readonly MojoGrimoire.Check.Untouched.checkPrintArg_vars
Assigning a plain value to a variable keeps steady every other variable.
Returning a plain value keeps steady every variable that it does not
move. Locating the reads of a place, checking a setter and checking a
plain `print` argument keep the variable records.
:::

:::readable MojoGrimoire.Check.Untouched.checkSimple_expr_vars MojoGrimoire.Check.Untouched.checkSimple_print_vars MojoGrimoire.Check.Untouched.checkSimple_ret_steady
An expression statement and a `print` of plain operands keep every
record and preserve reachability. A return can change reachability
while keeping other variables steady. In a function with no origin,
a return keeps steady every
variable that it neither moves nor, as the result of a function that
assigns `self`, writes.
:::

```pins
MojoGrimoire.Check.Untouched.plainLiteral 17802243344703787459

MojoGrimoire.Check.Untouched.plainInit 12020595497796619696

MojoGrimoire.Check.Untouched.plainExpr_wrongIntLiteral 14558461917790335240

MojoGrimoire.Check.Untouched.plainExpr_listUnknown 15796544412086708019

MojoGrimoire.Check.Untouched.Preserves.setAround 9113159207263214831

MojoGrimoire.Check.Untouched.Preserves.discard 12115696793013976086

MojoGrimoire.Check.Untouched.listLiteral_vars 7996580387855871779

MojoGrimoire.Check.Untouched.initKept 6923145282335522823

MojoGrimoire.Check.Untouched.checkInitValue_preserves 930465644080447174

MojoGrimoire.Check.Untouched.checkDeclInput_vars 3593748313624305843

MojoGrimoire.Check.Untouched.checkDiscardDecl_vars 13713942352716006633

MojoGrimoire.Check.Untouched.checkAssign_steady 6996747051786264154

MojoGrimoire.Check.Untouched.checkReturnValue_steady 9786668531598096047

MojoGrimoire.Check.Untouched.locateReads_readonly 15034709252729081369

MojoGrimoire.Check.Untouched.checkSetter_readonly 3641819705708652964

MojoGrimoire.Check.Untouched.checkPrintArg_vars 5232549887617541376

MojoGrimoire.Check.Untouched.checkSimple_expr_vars 14359439660087901970

MojoGrimoire.Check.Untouched.checkSimple_print_vars 13071260071236402351

MojoGrimoire.Check.Untouched.checkSimple_ret_steady 11269685618000098282

MojoGrimoire.Check.Untouched.valueAt_preserves 17390676788093150062
```
