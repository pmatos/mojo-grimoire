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
and so is a call that gives a pointer to a value that no variable holds, or that
changes a part of a subscript. A chain of comparisons makes its value in the same way.
:::

:::readable MojoGrimoire.Parse.BodyScope.lower MojoGrimoire.Parse.BodyScope.choose MojoGrimoire.Parse.BodyScope.lowerAll MojoGrimoire.Parse.BodyScope.lowerPlace MojoGrimoire.Parse.BodyScope.comprehend MojoGrimoire.Parse.BodyScope.lowerChain MojoGrimoire.Parse.BodyScope.lowerLinks MojoGrimoire.Parse.BodyScope.lowerLink MojoGrimoire.Parse.BodyScope.findReceiver MojoGrimoire.Parse.BodyScope.findChosen MojoGrimoire.Parse.BodyScope.findArm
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
result of a call. In the right operand of `and` and `or`, the conditional is
evaluated only when the left operand does not decide the result. When the
arms have no type in common, an error inside one of the three parts comes
before their `typeMismatch`. The clauses of a comprehension are evaluated in
the same way, as the loops and tests that they stand for. A chain of comparisons becomes statements in the
same way, by the rule of the last section.

In `f(a, (x := e), b)` the assignment runs as a statement of its own in the
turn of its operand: after what `a` evaluates, and before `b`. When a condition
skips the operand, nothing is assigned. A conditional whose arms are places
once their assignments are done, `x if c else (y := e)`, is a reference to one
of the places.

*Rule: a conditional receiver of a static method.* In `(a if c else b).f(e)`,
with $`f` static, the condition runs, and no arm when both are variables or fields
of variables. Otherwise the arm that the condition chooses is found too: a place
is read, though not copied, so it must have a value, and a value is made and
moved into the value of the conditional, which ends before the arguments run. A
transfer beside a place is a place.
:::

```pins
MojoGrimoire.Parse.Place.splits 11138560268885112235

MojoGrimoire.Parse.Expr.splits 17139968317085397655

MojoGrimoire.Parse.Expr.listSplits 1848707800825423231

MojoGrimoire.Parse.BodyScope.lower 8091764251618925437

MojoGrimoire.Parse.BodyScope.choose 1370554573176704257

MojoGrimoire.Parse.BodyScope.lowerAll 6652001902100048789

MojoGrimoire.Parse.BodyScope.lowerPlace 13564367771405892171

MojoGrimoire.Parse.BodyScope.comprehend 2880000118361152325

MojoGrimoire.Parse.BodyScope.lowerChain 17638539886538823706

MojoGrimoire.Parse.BodyScope.lowerLinks 10004698204171543558

MojoGrimoire.Parse.BodyScope.lowerLink 6884023619641567230

MojoGrimoire.Parse.BodyScope.findReceiver 12646595814878692557

MojoGrimoire.Parse.BodyScope.findChosen 1809378768613914128

MojoGrimoire.Parse.BodyScope.findArm 11561197118943493381
```
