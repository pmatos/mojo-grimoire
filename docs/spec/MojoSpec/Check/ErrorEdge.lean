import VersoManual
import MojoGrimoire.Check.ErrorEdge
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Edges of errors and returns" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.joinTries MojoGrimoire.Check.joinEdges MojoGrimoire.Check.joinErrors MojoGrimoire.Check.addError
*Joining the edges of two passes.* Where a loop body is followed twice,
the edges that each pass sends to the clause of a `try` or a
`finally` around the point, those of errors and those of returns, join,
clause by clause, as two branches do: a
part is uninitialized or moved out when either pass leaves it so. The edges of
errors are kept apart by the type of the error.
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
Error("e")` gives `uninitializedUse` at the `raise`.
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

:::readable MojoGrimoire.Check.State.taking MojoGrimoire.Check.reachingEdges MojoGrimoire.Check.State.holding
*Where each handler starts.* A handler for some types of error starts from what
the edges of these types leave. So a variable that only a call raising `EA`
leaves without a value can be read in the handler of `EB`. A literal condition
keeps only the branch for its value.
:::

*Rule: a handler that no error reaches.* When the body raises errors, but none
of a type that this handler takes, the handler is examined as if nothing had a
value in it: not its own error, nor any variable from outside, but for a
`read` parameter that is passed in a register. A value that it makes itself
lasts up to the next call that may raise, or the next point where two ways meet,
such as the end of an `if`. Each use of anything else is `uninitializedUse`:

```
var y = T(1)
try:
    f()  # raises EA
except EA:
    pass
except EB:
    use(y)  # uninitializedUse
```

The caller keeps every other `read`, `mut` and `ref` parameter, so the way out of
the function needs a value in each of them. So with a parameter `t: String` a
`return` in such a handler is `uninitializedAtExit`, and a `raise` or a call that
raises is `uninitializedUse` of `t`, the first such parameter; with only `n: Int`
both are fine.

What it leaves adds nothing where the paths join after the `try`. When
it stands in a `finally`, in a function that raises, with no other handler
around, an error that it sends out is `uninitializedUse` and a result
`uninitializedAtExit`.

```pins
MojoGrimoire.Check.onEdge 15746674816358881541

MojoGrimoire.Check.leaveEdge 11826852474105185788

MojoGrimoire.Check.joinTries 2680665653181062618

MojoGrimoire.Check.joinEdges 14487845108343602333

MojoGrimoire.Check.edgeTo 784175056190259416

MojoGrimoire.Check.leaveReturn 12093955135497843632

MojoGrimoire.Check.returnEdge 10391516065018819100

MojoGrimoire.Check.joinErrors 6469940072587386453

MojoGrimoire.Check.addError 9561229790049905066

MojoGrimoire.Check.State.taking 2147271488811476209

MojoGrimoire.Check.reachingEdges 11200620042101235555

MojoGrimoire.Check.State.holding 6616081424451465881
```
