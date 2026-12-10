import VersoManual
import MojoGrimoire.Soundness.ScalarReturn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a return" =>

:::moduleDocs
:::

A `return` leaves the body with a value. Returning an owned variable, a local or a `var` parameter, moves its value out and blanks its cell, a `read` or `mut` parameter, or a field of a struct parameter, is read, and any other value is computed. The owned variables are then destroyed, and only the cells of the body's variables change.

:::readable MojoGrimoire.Soundness.takeScalar
Moving the value out of a complete scalar local, owned and in a cell that no binding the function does not own shares, other than a reference bound with `ref`, gives that value, keeps the bindings of the body as cleanup needs them, and changes only cells of the body's variables.
:::

:::readable MojoGrimoire.Soundness.evalScalarReturn
The value of `return e`, for an expression `e` of the type `t`, a value type, a read through a reference included, is a value of `t`. Computing it keeps the bindings of the body, whose variables other than references still name only cells of their own, and changes no other cell.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.ret
A `return` gives back a value of the body's result type: the value of its expression, which has that type, or `None` for a bare `return`, which only a body whose result type is `None` contains. Control never reaches the end of a `return`.
:::

```pins
MojoGrimoire.Soundness.takeScalar 10049028657933907823

MojoGrimoire.Soundness.evalScalarReturn 256211750756034412

MojoGrimoire.Soundness.RunsStmt.ret 11755993313475493823
```
