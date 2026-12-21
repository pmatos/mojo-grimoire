import VersoManual
import MojoGrimoire.Check.ErrorEdge
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Error edges" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.joinTries
*Joining the edges of two passes.* Where a loop body is followed twice,
the error edges that each pass sends to the clause of a `try` or a
`finally` around the point join, clause by clause, as two branches do: a
part is uninitialized or moved out when either pass leaves it so.
:::

:::readable MojoGrimoire.Check.leaveEdge
*Leaving by an error edge.* An operation that can raise and can be
reached leaves by its error edge once its moves are done. Inside a `try`
or a `finally`, the variables in scope outside the protected body go to
its clause in the state they have then, joined with what its other edges
leave. Outside every one, the error leaves the function: each `mut`
parameter must hold its whole value then, and one that does not is a use
of an uninitialized value at the operation. For example, a function
with a `mut` parameter `w` that runs `eat(w^)` and then `raise
Error("e")` gives `uninitializedUse` at the `raise`.
:::

:::readable MojoGrimoire.Check.onEdge
*Where a clause starts.* A clause that error edges reach starts from what
they leave, joined. A handler that no edge reaches cannot be reached:
none of its uses of values is checked, and it adds nothing where the
paths join after the `try`. For example, a handler that reads a
variable declared without a value is accepted when the body of its `try`
only prints.
:::

```pins
MojoGrimoire.Check.onEdge 11497760634186044587

MojoGrimoire.Check.leaveEdge 15389985190657835489

MojoGrimoire.Check.joinTries 17858957791727908825
```
