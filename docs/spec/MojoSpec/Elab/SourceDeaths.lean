import VersoManual
import MojoGrimoire.Elab.SourceDeaths
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The death of what is copied" =>

:::moduleDocs
:::

In `f(a[0], b[0])`, with `var` parameters and with no later use of `a` and
`b`, the list `a` dies right after `a[0]` is copied, before `b[0]` is.

:::readable MojoGrimoire.Elab.placeMentions MojoGrimoire.Elab.exprMentions MojoGrimoire.Elab.exprsMentions
*Definition: mentions.* A variable is mentioned in an operation once for each
place of the operation that starts from it, a temporary that holds a call's
value once where it is filled too.
:::

:::readable MojoGrimoire.Elab.owns MojoGrimoire.Elab.madeBefore MojoGrimoire.Elab.clearOf MojoGrimoire.Elab.allClearOf MojoGrimoire.Elab.copiesPart
*Definition: operands that hold a part of a variable.* A parameter owns what
it is given when it is a `var` or a `deinit` parameter. An operand copies a
part of a variable $`x` when it is given to a parameter that owns it and is a
place that starts from $`x`, or a call that returns a reference into $`x`. An
operand is clear of $`x` when it holds no part of
it once it is evaluated: a literal, an operator's result, a call that returns
no reference, or a place of another variable that is no reference, or a
reference that a call returns into such variables only.
:::

:::readable MojoGrimoire.Elab.settleFrom
*Rule: the source of a copy.* A variable whose last use is a copy of its
whole or of a part, among the operands of an operation, dies right after that
copy, before the next operand is copied. This holds when every operand after
it is clear of the variable, and so is every one before it that is only read,
which is read once all copies are made.
:::

:::readable MojoGrimoire.Elab.foreignDeaths MojoGrimoire.Elab.earlierDeaths MojoGrimoire.Elab.earlierDeathsOf
*Rule: a copy before a nested literal.* When a list literal, or a subscript
read late, follows the copy, and none of its own operands holds a part of the
variable, the variable dies at the copy too, before the elements of that
literal are copied.
:::

:::readable MojoGrimoire.Elab.stripExprs_settleFrom
*Theorem: the operands stay the same.* Without the points of destruction, the
operands are the ones that were written.
:::

```pins
MojoGrimoire.Elab.placeMentions 10482955410398719997

MojoGrimoire.Elab.exprMentions 15388114422888299148

MojoGrimoire.Elab.exprsMentions 3677222927882340915

MojoGrimoire.Elab.owns 14717941088853187350

MojoGrimoire.Elab.madeBefore 196492511339825674

MojoGrimoire.Elab.clearOf 7618923506564118323

MojoGrimoire.Elab.allClearOf 14201181077195210640

MojoGrimoire.Elab.settleFrom 3045927888957998561

MojoGrimoire.Elab.foreignDeaths 2563721483119464746

MojoGrimoire.Elab.earlierDeaths 8266161541479201901

MojoGrimoire.Elab.earlierDeathsOf 4804840604906104090

MojoGrimoire.Elab.stripExprs_settleFrom 5804695719807035163

MojoGrimoire.Elab.copiesPart 15169107645076786350
```
