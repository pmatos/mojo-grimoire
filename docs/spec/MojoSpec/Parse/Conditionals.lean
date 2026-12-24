import VersoManual
import MojoGrimoire.Parse.Conditionals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The value of a conditional expression" =>

:::moduleDocs
:::

A conditional that is no reference to one of two places makes a new value.
What it does is written here with the statement `if`.

:::readable MojoGrimoire.Parse.Place.splits MojoGrimoire.Parse.Expr.splits MojoGrimoire.Parse.Expr.listSplits
*Definition: what holds a conditional.* An expression makes the value of a
conditional when it is one, or when one of its parts is, unless the
conditional is a reference to one of two places. What evaluates its operands
before it, because a conversion or a getter waits for them, is treated alike,
and so is a literal or a tuple whose elements are made in turns, in a program
that can see the order of its copies and moves,
and so is a call that gives a pointer to a value that no variable holds, or that
changes a part of a subscript, one of the library whose arguments run in
another order than that of its parameters, and a list that a loop makes
(`TyEnv.gathers`). A chain of comparisons makes its value in the same way.
:::

:::readable MojoGrimoire.Parse.BodyScope.lower MojoGrimoire.Parse.BodyScope.choose MojoGrimoire.Parse.BodyScope.lowerAll MojoGrimoire.Parse.BodyScope.lowerPlace MojoGrimoire.Parse.BodyScope.comprehend MojoGrimoire.Parse.BodyScope.lowerChain MojoGrimoire.Parse.BodyScope.lowerLinks MojoGrimoire.Parse.BodyScope.lowerLink
*Rule: evaluating a conditional.* The statement that holds `a if c else b`
runs the condition first and then only the arm that it chooses, which gives
its value to a hidden variable:

```
var h: T
if c:
    h = a
else:
    h = b
```

The statement then takes the value out of the variable, as it takes the
result of a call. A conditional of views has a rule of its own
(`BodyScope.chooseView`). In the right operand of `and` and `or`, the conditional is
evaluated only when the left operand does not decide the result. When the
arms have no type in common, an error inside one of the three parts comes
before their `typeMismatch`. The clauses of a comprehension are evaluated in
the same way, as the loops and tests that they stand for. A chain of comparisons becomes statements in the
same way, by the rule of the last section.

A call of the library with its arguments out of the order of the parameters
evaluates them in the order of the text, after its receiver (`hoistTurned`).

In `f(a, (x := e), b)` the assignment runs as a statement of its own in the
turn of its operand: after what `a` evaluates, and before `b`. When a condition
skips the operand, nothing is assigned. A conditional whose arms are places
once their assignments are done, `x if c else (y := e)`, is a reference to one
of the places.
:::

```pins
MojoGrimoire.Parse.Place.splits 11138560268885112235

MojoGrimoire.Parse.Expr.splits 14459635461877074791

MojoGrimoire.Parse.Expr.listSplits 1848707800825423231

MojoGrimoire.Parse.BodyScope.lower 3125204481442319681

MojoGrimoire.Parse.BodyScope.choose 1370554573176704257

MojoGrimoire.Parse.BodyScope.lowerAll 888335058262215722

MojoGrimoire.Parse.BodyScope.lowerPlace 13564367771405892171

MojoGrimoire.Parse.BodyScope.comprehend 11632319575116478418

MojoGrimoire.Parse.BodyScope.lowerChain 17638539886538823706

MojoGrimoire.Parse.BodyScope.lowerLinks 10004698204171543558

MojoGrimoire.Parse.BodyScope.lowerLink 6884023619641567230
```
