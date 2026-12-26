import VersoManual
import MojoGrimoire.Parse.OpenBlocks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Open blocks: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.OpenBlock
*Definition: an open block.* A block has the column of its statements and that of its header.

A block can have a *limit*, the column of the innermost `if`, `elif`, `else`,
`try`, `except`, function or type around it. A line that goes on with a
statement in the block stands to the right of the limit, even where an operand
is missing. Neither `while` nor `for` sets a limit.
:::

:::readable MojoGrimoire.Parse.caseColumn
*Rule: the columns of cases.* A `case` may stand less deep than the one before it, but no less deep
than its `match`. Its column is then that of the cases, so no later one may stand deeper:

```
match n:
        case 1:
            print("one")
    case 2:
        print("two")
case _:
    print("more")
```

Any other statement at the column of the `match` ends its cases.
:::

:::readable MojoGrimoire.Parse.closeBlocks
*Rule: the block of a statement.* A statement belongs to the block with its column. Every block with a
greater column ends before it. A column that belongs to no open block is a
syntax error on that line.
:::

```pins
MojoGrimoire.Parse.OpenBlock 1507947586934286176

MojoGrimoire.Parse.caseColumn 8242509496323611571

MojoGrimoire.Parse.closeBlocks 5085196706209022852
```
