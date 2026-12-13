import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing an expression statement" =>

:::moduleDocs
:::

An expression on a line of its own that is no place is evaluated and its result is discarded. A place there is only located. A call statement can call a function with scalar arguments and either fieldwise or explicit constructions, the standard library's `len` of an `Int` or of a list variable, or its `print` of values it writes. A call of a function evaluates its arguments, runs the function body at a smaller fuel, and discards what it gives back; `len` evaluates its argument and gives nothing back as a statement; `print` writes its arguments and gives `None`.

:::readable MojoGrimoire.Soundness.execExprStmt
An expression statement that is neither a place nor $`p\,\hat{}` keeps the scope. A discarded scalar result needs no destruction that changes a cell, so whatever holds of the store after evaluating the expression at a smaller fuel still holds after the statement.
:::

:::readable MojoGrimoire.Soundness.execDiscardedCall
A call used as a statement returns no value to its context. Its effects on the store remain visible to the following statements.
:::

:::readable MojoGrimoire.Soundness.placeRefRootRead MojoGrimoire.Soundness.placeRef_read MojoGrimoire.Soundness.RunsStmt.call MojoGrimoire.Soundness.RunsStmt.exprPlace MojoGrimoire.Soundness.RunsStmt.exprElem MojoGrimoire.Soundness.RunsStmt.expr
An expression statement of the fragment with a valid type keeps the frame. Every local variable still holds its cell, and every cell holds a value its variable allows. A changed scalar still has its original type. Calls, `len` and `print` included, use the rule for discarding a call result, and every other expression but a place uses its ordinary evaluation before the result is discarded. A place on a line of its own only locates its cell: locating a variable, a reference, or a field of a `read` parameter, is read-only, so the statement keeps the frame without destroying anything. Locating an element of a list variable evaluates its index, which may change scalars through `mut` arguments, and stops at an index out of bounds.
:::

```pins
MojoGrimoire.Soundness.execExprStmt 12770214530853855417

MojoGrimoire.Soundness.placeRefRootRead 12842164745491720276

MojoGrimoire.Soundness.placeRef_read 1988701352392378734

MojoGrimoire.Soundness.RunsStmt.call 7284473425945937390

MojoGrimoire.Soundness.RunsStmt.exprPlace 7712061897749091172

MojoGrimoire.Soundness.RunsStmt.exprElem 14932580405817085729

MojoGrimoire.Soundness.RunsStmt.expr 13123963462748830154

MojoGrimoire.Soundness.execDiscardedCall 8211098408717673435
```
