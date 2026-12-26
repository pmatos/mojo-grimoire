import VersoManual
import MojoGrimoire.Elab.SilentMoves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Moves that are not made" =>

:::moduleDocs
:::

With a struct $`T` that prints in its move initializer,

```
def main():
    var x = T(1)
    var y = x
    var z = y
    print(z.n)
```

moves one value once, not twice: $`y` is only another name for the value of $`x` until
$`z` takes it. $`z` is read in part, so the move from $`y` to $`z` is made.

:::readable MojoGrimoire.Elab.Line MojoGrimoire.Elab.Line.used MojoGrimoire.Elab.Line.breaks MojoGrimoire.Elab.takesWhole MojoGrimoire.Elab.isWhole MojoGrimoire.Elab.Line.takes
*Definition: a line.* The uses of a variable $`y` are followed from its declaration. The
walk fails when $`y` is used other than whole, or used at all once the line is broken. A
variable is used whole by a parameter that borrows or owns it. An operation uses its operands
together, once all of them are there: in `f(y, g())`, the call of $`g` comes before
the use of $`y`.
:::

:::readable MojoGrimoire.Elab.linePlace MojoGrimoire.Elab.lineExpr MojoGrimoire.Elab.lineArgs
*Rule: what breaks the line.* A call that may raise or that returns a reference, an element of
a list, of an array or of a tuple, a `ref` variable, and an `and` or an `or` break the
line for every use that comes later. A part of $`y`, `y^` and `f(y)`, where $`f` returns a
reference into $`y`, are no uses of the whole.
:::

:::readable MojoGrimoire.Elab.endsIn MojoGrimoire.Elab.endsAmong MojoGrimoire.Elab.namesStmt MojoGrimoire.Elab.namesBlock MojoGrimoire.Elab.lineStmt MojoGrimoire.Elab.lineBlock
*Rule: the line in a block.* A branch and a loop break the line, for what runs in them too. So
does a statement that assigns to the variable $`x` whose value $`y` has, and, when $`x` is a
field, one that names the variable that holds it. The walk stops where $`y` ends; when $`y` is
assigned again, the move is made.
:::

:::readable MojoGrimoire.Elab.silentMove MojoGrimoire.Elab.movesOut? MojoGrimoire.Elab.silence MojoGrimoire.Elab.silenceLate
*Rule: the move that is not made.* `var y = x` and `var y = T(copy=x)`, at the last use of the
variable or field $`x`, run no move initializer when the walk from there does not fail. Neither
does the first assignment to a variable that was declared with no value.
:::

:::readable MojoGrimoire.Elab.wholeOf? MojoGrimoire.Elab.withinDrops MojoGrimoire.Elab.loudStmt MojoGrimoire.Elab.loudBlock MojoGrimoire.Elab.visitsElement MojoGrimoire.Elab.visited?
*Rule: the elements of a loop.* In a loop over a container, a move out of the variable of the
loop is always made, and so is one out of a variable that took or copied its whole value.
:::

:::readable MojoGrimoire.Elab.stripExpr_withinDrops MojoGrimoire.Elab.stripStmt_loudStmt MojoGrimoire.Elab.stripBlock_loudBlock MojoGrimoire.Elab.stripExpr_silence MojoGrimoire.Elab.stripBlock_silenceLate
*Theorem: only drops change.* Leaving out a move, or making it after all, changes nothing that
is left once the drops are erased.
:::

```pins

MojoGrimoire.Elab.Line 1737445371851835279

MojoGrimoire.Elab.Line.used 2118527282605562993

MojoGrimoire.Elab.Line.breaks 13789876844599973841

MojoGrimoire.Elab.takesWhole 9924684360189666778

MojoGrimoire.Elab.isWhole 12154778767892168194

MojoGrimoire.Elab.Line.takes 4090832765922620288

MojoGrimoire.Elab.linePlace 2832158756280038333

MojoGrimoire.Elab.lineExpr 12764444755245930863

MojoGrimoire.Elab.lineArgs 5875195972514255038

MojoGrimoire.Elab.endsIn 7892789144125692500

MojoGrimoire.Elab.endsAmong 6152920717644248228

MojoGrimoire.Elab.namesStmt 12993720844144884638

MojoGrimoire.Elab.namesBlock 793559018644252079

MojoGrimoire.Elab.lineStmt 13186592327978827958

MojoGrimoire.Elab.lineBlock 3171893216260465758

MojoGrimoire.Elab.silentMove 7639905461349833251

MojoGrimoire.Elab.movesOut? 12366842482872225268

MojoGrimoire.Elab.silence 7206241880380376125

MojoGrimoire.Elab.silenceLate 9638489562017502933

MojoGrimoire.Elab.wholeOf? 1506080174269677555

MojoGrimoire.Elab.withinDrops 15698767553744645182

MojoGrimoire.Elab.loudStmt 8161512668399618763

MojoGrimoire.Elab.loudBlock 10904114616827291900

MojoGrimoire.Elab.visitsElement 7963806949660336086

MojoGrimoire.Elab.visited? 13794051535266652795

MojoGrimoire.Elab.stripExpr_withinDrops 10439478655606400656

MojoGrimoire.Elab.stripStmt_loudStmt 6066243715959056077

MojoGrimoire.Elab.stripBlock_loudBlock 7477698911105530544

MojoGrimoire.Elab.stripExpr_silence 9738929345480824733

MojoGrimoire.Elab.stripBlock_silenceLate 5888282655305208914
```
