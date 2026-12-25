import VersoManual
import MojoGrimoire.Parse.LoopElse
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The `else` block of a loop: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Stmt.ownJump MojoGrimoire.Parse.blockOwnJump MojoGrimoire.Parse.jumpCode MojoGrimoire.Parse.Stmt.recordJumps MojoGrimoire.Parse.blockRecordJumps
*Definition: jumps out of a block.* A `break` or a `continue` belongs to the
innermost loop around it, so one inside a loop of the block is not one of the
block. A jump of an `else` block belongs to the loop around the whole
statement. It is recorded in a hidden variable, which holds 1 for a `break`
and 2 for a `continue`, and a `break` stands in its place. The failure of a case
of a `match` in the block is no jump of a loop.
:::

:::readable MojoGrimoire.Parse.iteratorName MojoGrimoire.Parse.asksIterator
*Definition: the iterator of the program.* A `for` over a struct of the program
keeps the iterator that `__iter__` gave in a hidden variable, and asks it for each
element.
:::

:::readable MojoGrimoire.Parse.asksFirst? MojoGrimoire.Parse.caseElse MojoGrimoire.Parse.loopParts MojoGrimoire.Parse.leaves MojoGrimoire.Parse.ownNames MojoGrimoire.Parse.joinElse
*Rule: the `else` of a loop.* The block after `else` runs once, when the
condition of a `while` is false or the iterator of a `for` has nothing left,
and not after a `break`. So

```
while c:
    b
else:
    e
```

is the loop

```
while True:
    if c:
        b
    else:
        e
        break
```

where a `continue` of `b` tests `c` again. The two sides are two paths to
what follows. A variable that only `e` initializes has no value after a
`break`, and a value last read in `e` dies before what follows a `break`
goes on. The names of `b`, and the variable of a `for`, are not
in scope in `e`.

A `break` or a `continue` in `e` leaves this loop first. The loop around then
takes the jump that the hidden variable records. When `b` has no `break` of
its own, every end of the loop leads to `e`, which stands after the loop, and
its jumps are those of the loop around.

A `for` over an iterator of the program leaves its loop where `__next__` raises
`StopIteration`, so $`e` stands there, before the `break`.

The statements that a `for` needs before its first value, such as those
that make its iterator and hold what it refers to, stand before the loop, and those that the condition of
a `while` needs stand in it. Their variables get names of their own, since
what `e` needs may have the same ones.

The condition of `while case p = x` is false when $`p` does not match $`x`. When
$`p` matches every value, only a `break` ends the loop, and `e` never runs.
:::

:::readable MojoGrimoire.Parse.Stmt.joinElses MojoGrimoire.Parse.blockJoinElses MojoGrimoire.Parse.joinLoopElses
*Definition: the loops of a program.* Each loop with an `else` takes the form
above once the types of the program are known, the loops inside it first.
The hidden variables are numbered in each body.
:::

```pins

MojoGrimoire.Parse.jumpCode 10137918867060428708

MojoGrimoire.Parse.Stmt.recordJumps 9100815832856406871

MojoGrimoire.Parse.blockRecordJumps 16168989183724490757

MojoGrimoire.Parse.loopParts 7461744228669483788

MojoGrimoire.Parse.leaves 12441046680588906289

MojoGrimoire.Parse.joinElse 14535495251385310423

MojoGrimoire.Parse.Stmt.joinElses 7570602832926750491

MojoGrimoire.Parse.blockJoinElses 1912438602878849054

MojoGrimoire.Parse.joinLoopElses 6267525978716403

MojoGrimoire.Parse.ownNames 5964624355703511148

MojoGrimoire.Parse.asksFirst? 4224085427700004278

MojoGrimoire.Parse.iteratorName 18080496040994640222

MojoGrimoire.Parse.asksIterator 2607164476777130792

MojoGrimoire.Parse.Stmt.ownJump 13933084707967810324

MojoGrimoire.Parse.blockOwnJump 6930925781147319094

MojoGrimoire.Parse.caseElse 2989949136961908549
```
