import VersoManual
import MojoGrimoire.Core.Moves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Moves at a last use, as they are written" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.Place.isPath MojoGrimoire.Core.Place.samePath MojoGrimoire.Core.samePath_self
*Definition: a field path.* A variable, a field of it, and a field of such a
field, at any depth, are field paths. An element and a reference are none. Two
paths are the same when they name the same fields of the same variable.
:::

:::readable MojoGrimoire.Core.movedOf MojoGrimoire.Core.Expr.moved? MojoGrimoire.Core.moved?_movedOf MojoGrimoire.Core.Expr.asTransfer
*Definition: a move at a last use.* The value of a field path $`p` that
dies as it is read, `movedOf p`, is $`p` moved out: the destination takes
the value of $`p`, as it takes that of the transfer `p^`, and no copy is
made. Only the destruction of values writes it, where a copy into a
destination that owns it would be the last use of $`p`.
:::

:::readable MojoGrimoire.Core.movedApart MojoGrimoire.Core.Expr.movedApart?
*Definition: a move into a temporary.* In `f(h.t, h.n)` the operation still
reads `h.n` when the field `h.t` moves. The value of `h.t`, written
`movedApart p`, then moves into a temporary in the turn that its copy would
have, and from there into the parameter.
:::

:::readable MojoGrimoire.Core.silentOf MojoGrimoire.Core.Expr.silent?
*Definition: a move that is not made.* `silentOf p`, the value of a new variable, is
the value of the field path $`p` where it is: the variable is another name for it, and no
move initializer runs. `T(copy=p)` can stand for $`p` there.
:::

:::readable MojoGrimoire.Core.movedIn MojoGrimoire.Core.builtIn MojoGrimoire.Core.Expr.isMovedIn MojoGrimoire.Core.Expr.isBuiltIn
*Definition: where a result is built.* The value of a call that may raise is built elsewhere and
moves into its variable (`movedIn`), or is built in the variable (`builtIn`).
:::

:::readable MojoGrimoire.Core.takenReceiver MojoGrimoire.Core.Place.taken MojoGrimoire.Core.Place.heldIn MojoGrimoire.Core.Expr.takenReceiver?
*Definition: a receiver that moves.* A call $`p.m(\ldots)` whose `self` is a
`var` parameter takes the value of the field path $`p` as an argument does,
written `p^` at the head of the places that die once its operands are read.
It is `p^^` when $`p` moves into a temporary first. So does a call on the
whole value of another call, held in a temporary (`Place.heldIn`).
:::

:::readable MojoGrimoire.Core.dyingAfter MojoGrimoire.Core.Expr.dyingAfter?
*Definition: a copy that ends its source.* `dyingAfter e ds`, an operand of
an operation, is a copy made in its turn of the place $`e`, or of what the
reference that the call $`e` returns points to, right after which the places
`ds` die. Only the destruction of values writes it.
:::

```pins
MojoGrimoire.Core.Place.isPath 18086110437438053766

MojoGrimoire.Core.Place.samePath 9725021907771501673

MojoGrimoire.Core.samePath_self 13243128368367819266

MojoGrimoire.Core.movedOf 9494770149187863670

MojoGrimoire.Core.Expr.moved? 15868548777184569129

MojoGrimoire.Core.movedApart 1976626643844816483

MojoGrimoire.Core.Expr.movedApart? 14382359550480701243

MojoGrimoire.Core.moved?_movedOf 7388380032412353131

MojoGrimoire.Core.dyingAfter 13671543161485451750

MojoGrimoire.Core.Expr.dyingAfter? 7780444565312237995

MojoGrimoire.Core.takenReceiver 5209145512608529700

MojoGrimoire.Core.Place.taken 3864432508719361729

MojoGrimoire.Core.Place.heldIn 12439496336017151951

MojoGrimoire.Core.Expr.takenReceiver? 851296771681267570

MojoGrimoire.Core.Expr.asTransfer 4601774142101429765

MojoGrimoire.Core.silentOf 2815839277658470280

MojoGrimoire.Core.Expr.silent? 13941564283688890570

MojoGrimoire.Core.movedIn 9618019871897980344

MojoGrimoire.Core.builtIn 7814192009064435072

MojoGrimoire.Core.Expr.isMovedIn 3735392271154573777

MojoGrimoire.Core.Expr.isBuiltIn 1856792065005348667
```
