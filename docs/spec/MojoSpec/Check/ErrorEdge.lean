import VersoManual
import MojoGrimoire.Check.ErrorEdge
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Edges of errors and returns" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.joinTries MojoGrimoire.Check.joinEdges
*Joining the edges of two passes.* Where a loop body is followed twice,
the edges that each pass sends to the clause of a `try` or a
`finally` around the point, those of errors and those of returns, join,
clause by clause, as two branches do: a
part is uninitialized or moved out when either pass leaves it so.
:::

:::readable MojoGrimoire.Check.leaveEdge MojoGrimoire.Check.edgeTo
*Leaving by an error edge.* An operation that can raise and can be
reached leaves by its error edge once its moves are done. Inside a `try`
or a `finally`, the variables in scope outside the protected body go to
its clause in the state they have then, joined with what its other edges
leave. Outside every one, the error leaves the function: each `mut`
parameter must hold its whole value then, and one that does not is a use
of an uninitialized value at the operation. For example, a function
with a `mut` parameter `w` that runs `eat(w^)` and then `raise
Error("e")` gives `uninitializedUse` at the `raise`. The variables that the
edge leaves behind end there. One that may not be destroyed, such as an
`Allocation` that a later `dealloc` gives back, is
`missingExplicitDestruction`, and so is the `self` of an `__init__` that has built
a field with such memory.
:::

:::readable MojoGrimoire.Check.leaveReturn MojoGrimoire.Check.returnEdge
*Leaving by a return.* A `return` in the body of a `finally` goes to that
cleanup first, past every handler between them, and the variables declared
inside the body end there. The checks of what a function must hold when it
returns wait until no cleanup is left on the way. So a cleanup may give a
`mut` parameter, or the `self` of an initializer, the value that it lacks at
the `return`:

```
def f(mut w: W) -> Int:
    try:
        eat(w^)
        return 5
    finally:
        w = W(3)
```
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
MojoGrimoire.Check.onEdge 15746674816358881541

MojoGrimoire.Check.leaveEdge 10334271321353557885

MojoGrimoire.Check.joinTries 7694183001268806690

MojoGrimoire.Check.joinEdges 14487845108343602333

MojoGrimoire.Check.edgeTo 784175056190259416

MojoGrimoire.Check.leaveReturn 11758334574999006601

MojoGrimoire.Check.returnEdge 10391516065018819100
```
