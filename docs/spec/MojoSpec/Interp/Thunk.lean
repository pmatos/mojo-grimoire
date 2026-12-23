import VersoManual
import MojoGrimoire.Interp.Thunk
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running a call of a value: readable blocks" =>

:::moduleDocs
:::

How a call of a function value runs.

:::readable MojoGrimoire.Interp.thunkArgs MojoGrimoire.Interp.convertArgs MojoGrimoire.Interp.dropConverted
*Definition: arguments that a conversion takes.* A function type may take
as `var` a parameter that its function takes `read`, since the function
converts to that type. The call then moves or copies such an argument into
a value of its own, which the function reads, and destroys that value
once the function returns, the last such argument first.
:::

:::readable MojoGrimoire.Interp.callValueWith
*Definition: the call of a value.* A call of a value prepares its callee
as its first operand, passed by value, and its arguments for the
parameters of the callee's type, in order: a callee that is an expression
is evaluated first, and a callee that is a place is read with the other
operands, after the arguments are evaluated. The callee's value is a
function of the program. The call destroys what dies once the operands
are read, and calls the function. Once it returns, the values that a
conversion took are destroyed, then the call ends as any call does, with
the value it gives.
:::

```pins
MojoGrimoire.Interp.thunkArgs 17816355394882227351

MojoGrimoire.Interp.convertArgs 11596664163017338400

MojoGrimoire.Interp.dropConverted 12119554611163037340

MojoGrimoire.Interp.callValueWith 11556220861293127323

```
