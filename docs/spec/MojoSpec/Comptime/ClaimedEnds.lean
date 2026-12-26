import VersoManual
import MojoGrimoire.Comptime.ClaimedEnds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ends that a claim gives: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Ways MojoGrimoire.Comptime.waysThrough MojoGrimoire.Comptime.waysOf MojoGrimoire.Comptime.keptThrough
*Definition: a variable that is kept.* A way through a body keeps a variable when no
statement on it moves the variable away or returns it. A way ends with `return`, `raise` or
`comptime assert False`. Both branches of a `comptime if` are ways, as those of an `if` are.
:::

:::readable MojoGrimoire.Comptime.endClaimed MojoGrimoire.Comptime.typedBefore MojoGrimoire.Comptime.refuseClaimed
*Rule: a claim comes too late for what is there.* `comptime if conforms_to(T, Deinitable)`
and `comptime assert conforms_to(T, Deinitable)` let the code after them destroy a value of
the type `T` that they make. A variable that was there before does not die by itself, not
even in that branch. So a parameter that owns its value, and a variable declared before the
`comptime assert`, must be given away on each way through the body. One that is kept is
`missingExplicitDestruction`:
```
def drop[T: Movable](var x: T):
    comptime if conforms_to(T, Deinitable):
        print("gone")  # x is still there: missingExplicitDestruction
```
With `where conforms_to(T, Deinitable)` in the signature the claim holds from the start, and
`x` dies as any other variable does.
:::

```pins

MojoGrimoire.Comptime.Ways 653563432635974791

MojoGrimoire.Comptime.waysThrough 14978787614545971833

MojoGrimoire.Comptime.waysOf 16091523572009664307

MojoGrimoire.Comptime.keptThrough 123902358448413108

MojoGrimoire.Comptime.endClaimed 17238213351885544033

MojoGrimoire.Comptime.typedBefore 2397032093041746525

MojoGrimoire.Comptime.refuseClaimed 2245129672834704659
```
