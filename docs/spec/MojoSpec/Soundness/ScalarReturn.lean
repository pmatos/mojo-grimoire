import VersoManual
import MojoGrimoire.Soundness.ScalarReturn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a return" =>

:::moduleDocs (fingerprint := "7810295779450237119")
:::

A `return` leaves the body with a value. Returning an owned local moves its value out and blanks its cell; any other value is computed. The owned locals are then destroyed, and only the cells of the body's variables change.

:::readable MojoGrimoire.Soundness.takeScalar (fingerprint := "6225271133672248174")
Moving the value out of a complete scalar local gives that value and blanks its cell, and no other cell.
:::

:::readable MojoGrimoire.Soundness.evalScalarReturn (fingerprint := "15666631495417138419")
The value of `return e`, for a scalar expression `e` of the type `t`, is a value of `t`. Computing it and destroying the owned locals keeps the bindings of the body, which still name only cells of its own, and changes no other cell.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.ret (fingerprint := "14378732491904755846")
A `return` gives back a value of the body's result type: the value of its expression, which has that type, or `None` for a bare `return`, which only a body whose result type is `None` contains. Control never reaches the end of a `return`.
:::
