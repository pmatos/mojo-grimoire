import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing an expression statement" =>

:::moduleDocs (fingerprint := "4798469574584245386")
:::

An expression on a line of its own that is no place is evaluated and its result is discarded. A place there is only located. A call statement can call a function with scalar arguments and constructions, the standard library's `len` of an `Int` or of a list variable, or its `print` of values it writes. A call of a function evaluates its arguments, runs the function body at a smaller fuel, and discards what it gives back; `len` evaluates its argument and gives nothing back as a statement; `print` writes its arguments and gives `None`.

:::readable MojoGrimoire.Soundness.execExprStmt (fingerprint := "4249904740727532530")
An expression statement that is neither a place nor $`p\,\hat{}` keeps the scope and preserves the expression's scalar writes when its evaluation at a smaller fuel gives a value of its type and makes only those writes. Destroying that result changes no store cell.
:::

:::readable MojoGrimoire.Soundness.placeRefRootRead MojoGrimoire.Soundness.placeRef_read MojoGrimoire.Soundness.RunsStmt.call MojoGrimoire.Soundness.RunsStmt.exprPlace MojoGrimoire.Soundness.RunsStmt.exprElem MojoGrimoire.Soundness.RunsStmt.expr (fingerprint := "16744761124535798055")
An expression statement of the fragment with a valid type keeps the frame. Every local variable still holds its cell, and every cell holds a value its variable allows. A changed scalar still has its original type. Calls, `len` and `print` included, use the rule for discarding a call result, and every other expression but a place uses its ordinary evaluation before the result is discarded. A place on a line of its own only locates its cell: locating a variable, or a field of a `read` parameter, is read-only, so the statement keeps the frame without destroying anything. Locating an element of a list variable evaluates its index, which may change scalars through `mut` arguments, and stops at an index out of bounds.
:::
