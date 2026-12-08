import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing an expression statement" =>

:::moduleDocs (fingerprint := "889883848708005452")
:::

An expression on a line of its own is evaluated and its result is discarded. A call statement can call a function with scalar arguments and constructions, the standard library's `len` of an `Int` or of a list variable, or its `print` of values it writes. A call of a function evaluates its arguments, runs the function body at a smaller fuel, and discards what it gives back; `len` evaluates its argument and gives nothing back as a statement; `print` writes its arguments and gives `None`.

:::readable MojoGrimoire.Soundness.execExprStmt (fingerprint := "14681708412001063272")
An expression statement keeps the scope and preserves the expression's scalar writes when its evaluation at a smaller fuel gives a value of its type and makes only those writes. Destroying that result changes no store cell.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.call MojoGrimoire.Soundness.RunsStmt.expr (fingerprint := "5539567909431795499")
An expression statement of the fragment with a valid type keeps the frame. Every local variable still holds its cell, and every cell holds a value its variable allows. A changed scalar still has its original type. Calls, `len` and `print` included, use the rule for discarding a call result, and all other expressions use their ordinary evaluation before the result is discarded.
:::
