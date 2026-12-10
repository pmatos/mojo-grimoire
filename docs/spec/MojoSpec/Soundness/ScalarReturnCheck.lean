import VersoManual
import MojoGrimoire.Soundness.ScalarReturnCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a return" =>

:::moduleDocs
:::

A `return` must give a value of the body's result type, and a bare `return` belongs only in a body whose result type is `None`. Returning an owned local moves its value out, which changes only that local's initialization. Nothing after a `return` is reachable.

:::readable MojoGrimoire.Soundness.exitReads
Validating what the body leaves at a `return` changes nothing but the changes it records.
:::

:::readable MojoGrimoire.Soundness.transferVar MojoGrimoire.Soundness.setVar_layout
Moving an owned scalar out of its local gives the local's type and changes only that local, keeping its name, type and ownership, so the frame keeps its layout.
:::

:::readable MojoGrimoire.Soundness.ReturnChecked MojoGrimoire.Soundness.checkedReturnValue
In a program of the fragment of struct parameters, the value of `return e`, for an expression `e` of the fragment that uses list variables and references only where the fragment allows, has the result type: an owned variable is moved out, and any other value, a `read` or `mut` parameter, a reference, a field read or a call included, is read. The frame keeps its layout, and the phase and the mode of validation are unchanged.
:::

:::readable MojoGrimoire.Soundness.checkedRetStmt
In a program of the fragment of struct parameters, a valid `return`, whose value is an expression of the fragment that uses list variables and references only where the fragment allows, in a body with no origin, a result `None`, `Int` or `Bool`, and parameters its arguments may be passed to, gives back a value of the body's result type, and nothing after it is reachable.
:::

```pins
MojoGrimoire.Soundness.exitReads 7768848823737349446

MojoGrimoire.Soundness.transferVar 9191265388566177460

MojoGrimoire.Soundness.setVar_layout 4153335108167608167

MojoGrimoire.Soundness.ReturnChecked 5488917925554229360

MojoGrimoire.Soundness.checkedReturnValue 1483723689303307471

MojoGrimoire.Soundness.checkedRetStmt 1163883310674200487
```
