import VersoManual
import MojoGrimoire.Soundness.ScalarReturn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a return" =>

:::moduleDocs (fingerprint := "13758387099554740143")
:::

A `return` leaves the body with a value. Returning an owned variable, a local or a `var` parameter, moves its value out and blanks its cell, a `read` parameter is read, and any other value is computed. The owned variables are then destroyed, and only the cells of the body's variables change.

:::readable MojoGrimoire.Soundness.takeScalar (fingerprint := "6225271133672248174")
Moving the value out of a complete scalar local gives that value, and changes only cells of the body's variables.
:::

:::readable MojoGrimoire.Soundness.evalScalarReturn (fingerprint := "9869479323863126241")
The value of `return e`, for a scalar expression `e` of the type `t`, is a value of `t`. Computing it keeps the bindings of the body, which still name only cells of its own, and changes no other cell.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.ret (fingerprint := "1493461370383244532")
A `return` gives back a value of the body's result type: the value of its expression, which has that type, or `None` for a bare `return`, which only a body whose result type is `None` contains. Control never reaches the end of a `return`.
:::
