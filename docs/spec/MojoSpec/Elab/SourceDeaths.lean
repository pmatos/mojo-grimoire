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

:::readable MojoGrimoire.Elab.pathName MojoGrimoire.Elab.refsInto MojoGrimoire.Elab.refersFrom
*Definition: what a `ref` variable refers into.* After `ref r = h.t`, where $`h` is a variable
other than a `ref` variable, $`r` may refer into the field `h.t` alone. This holds for a path of
several fields too. Otherwise `ref r = e` can refer into each variable that $`e` names, and
into what any `ref` variable it names may refer into. So after `ref q = h.t` and `ref r = q`,
$`r` may refer into $`q` and $`h`. While $`r` is still to be read, so are these.
:::

:::readable MojoGrimoire.Elab.meetsPath MojoGrimoire.Elab.namedRefs MojoGrimoire.Elab.refersToAll MojoGrimoire.Elab.refersFromCounted MojoGrimoire.Elab.refsInto_any MojoGrimoire.Elab.refersToAll_value MojoGrimoire.Elab.refersFromCounted_value
*Theorem: the named references suffice.* The variables that $`r` may refer into after `ref r = e`,
other than after a `ref r = h.t` that gives the field alone, are those that $`e` names, and those that
a `ref` variable named in $`e` may refer into. Finding first
what the named references may refer into, and then testing each variable against that alone and not
against all that is in scope, gives the same variables in the same order.
:::

:::readable MojoGrimoire.Elab.owns MojoGrimoire.Elab.madeBefore MojoGrimoire.Elab.clearRoot MojoGrimoire.Elab.clearOf MojoGrimoire.Elab.allClearOf MojoGrimoire.Elab.copiesPart
*Definition: operands that hold a part of a variable.* A parameter owns what
it is given when it is a `var` or a `deinit` parameter. An operand copies a
part of a variable $`x` when it is given to a parameter that owns it and is a
place that starts from $`x` or from a `ref` variable that may refer into $`x`, or a call that
returns a reference into $`x`. An
operand is clear of $`x` when it holds no part of
it once it is evaluated: a literal, an operator's result, a call that returns
no reference, or a place of another variable that is no `ref` into $`x`, or a
reference that a call returns into such variables only.
:::

:::readable MojoGrimoire.Elab.settleFrom
*Rule: the source of a copy.* A variable whose last use is a copy of its
whole or of a part, among the operands of an operation, dies right after that
copy, before the next operand is copied. This holds when every operand after
it is clear of the variable, and so is every one before it that is only read,
which is read once all copies are made.
:::

In `f(a, b[0], r)` after `ref r = a`, the variable `a` is copied and dies only after `r` is
copied too, while `b` dies right after its copy.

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
MojoGrimoire.Elab.placeMentions 15390740653171268343

MojoGrimoire.Elab.exprMentions 14461881133455899379

MojoGrimoire.Elab.exprsMentions 1473445256082347265

MojoGrimoire.Elab.owns 228893816168810342

MojoGrimoire.Elab.madeBefore 13728390707250290315

MojoGrimoire.Elab.clearOf 15422161952914865447

MojoGrimoire.Elab.allClearOf 9759449756859948430

MojoGrimoire.Elab.settleFrom 12264589617941857122

MojoGrimoire.Elab.foreignDeaths 6790220927481558100

MojoGrimoire.Elab.earlierDeaths 3854391526126177910

MojoGrimoire.Elab.earlierDeathsOf 16315167562550466591

MojoGrimoire.Elab.stripExprs_settleFrom 5804695719807035163

MojoGrimoire.Elab.copiesPart 8011340542465910028

MojoGrimoire.Elab.pathName 9224931881210471292

MojoGrimoire.Elab.refsInto 9884622772041251656

MojoGrimoire.Elab.refersFrom 7131965506320351267

MojoGrimoire.Elab.clearRoot 10747691777783150232

MojoGrimoire.Elab.meetsPath 4086955218811304718

MojoGrimoire.Elab.namedRefs 1674659590536839436

MojoGrimoire.Elab.refersToAll 3015491292734926840

MojoGrimoire.Elab.refersFromCounted 14489774652159435269

MojoGrimoire.Elab.refsInto_any 3359034696628646020

MojoGrimoire.Elab.refersToAll_value 5998929061917269606

MojoGrimoire.Elab.refersFromCounted_value 9850531484002262870
```
