import VersoManual
import MojoGrimoire.Parse.Continuation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The lines of a conditional expression" =>

:::moduleDocs
:::

Lines are joined inside parentheses. The two words of a conditional
expression join them too.

:::readable MojoGrimoire.Parse.joinLine MojoGrimoire.Parse.acceptTernaryIf MojoGrimoire.Parse.expectTernaryElse
*Rule: a conditional on several lines.* In `a if c else b`, the `else` may
start a line, at the indentation of the statement or deeper. The `if` may
start only a line that is deeper than the statement: at the same
indentation it starts a statement of its own. A line may also end after
either word, and the next one then has any indentation that a line may have
there. A conditional without its `else` is a `syntaxError`.
:::

:::readable MojoGrimoire.Parse.withoutDedent
*Definition: the end of a line that continues a statement.* A deeper line
that continues a statement opens no block. The statement after it stands at
the indentation of the first line, so a line that stays at the deeper one,
and is no part of the conditional, is a `syntaxError`.
:::

```pins

MojoGrimoire.Parse.joinLine 13823876364851718551


MojoGrimoire.Parse.acceptTernaryIf 13511969200996408713

MojoGrimoire.Parse.expectTernaryElse 16366003407476089457

MojoGrimoire.Parse.withoutDedent 11914118000458990946
```
