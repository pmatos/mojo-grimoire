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
conditional is a reference to one of two places. A chain of comparisons makes
its value in the same way.
:::

:::readable MojoGrimoire.Parse.BodyScope.lower MojoGrimoire.Parse.BodyScope.choose MojoGrimoire.Parse.BodyScope.lowerAll MojoGrimoire.Parse.BodyScope.lowerPlace MojoGrimoire.Parse.BodyScope.comprehend MojoGrimoire.Parse.elementsOf MojoGrimoire.Parse.BodyScope.lowerChain MojoGrimoire.Parse.BodyScope.lowerLinks MojoGrimoire.Parse.BodyScope.lowerLink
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
:::

:::readable MojoGrimoire.Parse.BodyScope.twoUses MojoGrimoire.Parse.BodyScope.keepSecond MojoGrimoire.Parse.BodyScope.literalChain?
*Rule: evaluating a chain of comparisons.* The statement that holds
`a < b < c < d` compares `a` and `b` first, and each other pair only when the
comparison before it is true:

```
var h = a < b
var m = b
if h:
    h = m < c
    if h:
        h = c < d
```

The second operand becomes a value of its own right after the first
comparison, even when that one is false: a variable at its last use moves into
it, and any other place is copied. A value that an operation made, and `b^`,
stay as they are. Each later operand is only borrowed by its two comparisons.
A getter whose place also has a setter runs for each comparison that reads it,
with the index that it had.

Every comparison but the last needs a truth value. All of them give one type,
which is passed by value, and the first may not raise. A chain in which every
comparison is one of literals is a constant.
:::

:::readable MojoGrimoire.Parse.BodyScope.hoist MojoGrimoire.Parse.BodyScope.hoistAll MojoGrimoire.Parse.BodyScope.hoistPlace MojoGrimoire.Parse.BodyScope.save MojoGrimoire.Parse.BodyScope.beforeConversions MojoGrimoire.Parse.BodyScope.lowerCall
*Rule: what comes before a conditional.* The operands on the left of a
conditional run their calls, and find the elements that they name, before
its condition. The places that they name are read later, once the operation
itself runs. So in `f(g(), x, a if c else b)` the call `g()` comes before
`c`, and the value of `x` is the one that it has after the arm. The arguments
of a call are evaluated in the same way before one of them converts, when a
later one does something, or when they stand in another order than the
parameters: what is left of the call then follows the parameters.
:::

:::readable MojoGrimoire.Parse.BodyScope.giveArm MojoGrimoire.Parse.madeByCall
*Rule: the value of an arm.* An arm that names a place gives its value as an
assignment takes it: a variable at its last use moves, and any other place
is copied. This holds also where the conditional is only borrowed. The value
that a call or an operation makes in an arm, and one that converts, is moved
once into the value of the conditional.
:::

:::readable MojoGrimoire.Parse.emptyValue MojoGrimoire.Parse.appends MojoGrimoire.Parse.dryRun
*Rule: evaluating a comprehension.* `[e for x in xs if c]` is a hidden variable
and the statements that the comprehension abbreviates, which run before the
statement that holds it:

```
var h = X()
for x in xs:
    if c:
        h.append(e)
```

The clauses nest in the order of the text. `X` is the type expected of the
comprehension, if there is one: any type that makes a value without an
argument and has the method `append`. A type without the method is
`missingMethod`. An element `[]` is `invalidType`, whatever is expected.
With no type expected, `X` is `List[T]`, where `T` is the
type that `var y = e` gives `y`. The parameter of a call, an operand, an
arm of a conditional and the element of another comprehension expect no type.
:::

```pins

MojoGrimoire.Parse.Place.splits 2223135900283777243

MojoGrimoire.Parse.Expr.splits 14330409079122059266

MojoGrimoire.Parse.Expr.listSplits 1848707800825423231

MojoGrimoire.Parse.BodyScope.lower 6194191777126280654

MojoGrimoire.Parse.BodyScope.choose 1370554573176704257

MojoGrimoire.Parse.BodyScope.lowerAll 6652001902100048789

MojoGrimoire.Parse.BodyScope.lowerPlace 10040607415574876062

MojoGrimoire.Parse.BodyScope.comprehend 12931992842747723470

MojoGrimoire.Parse.elementsOf 4948928353019047182

MojoGrimoire.Parse.BodyScope.lowerChain 17638539886538823706

MojoGrimoire.Parse.BodyScope.lowerLinks 10004698204171543558

MojoGrimoire.Parse.BodyScope.lowerLink 6884023619641567230

MojoGrimoire.Parse.BodyScope.twoUses 12769924044181546148

MojoGrimoire.Parse.BodyScope.keepSecond 16097748303618103375

MojoGrimoire.Parse.BodyScope.literalChain? 17061122898780990675

MojoGrimoire.Parse.BodyScope.hoist 624809244110088739

MojoGrimoire.Parse.BodyScope.hoistAll 15250866209090071352

MojoGrimoire.Parse.BodyScope.hoistPlace 8699567560298681672

MojoGrimoire.Parse.BodyScope.save 8539118517495995550

MojoGrimoire.Parse.BodyScope.beforeConversions 1425067089864353531

MojoGrimoire.Parse.BodyScope.lowerCall 10375299062173723240

MojoGrimoire.Parse.BodyScope.giveArm 15209844368666801602

MojoGrimoire.Parse.madeByCall 6748596588528376571

MojoGrimoire.Parse.emptyValue 5802110229557791313

MojoGrimoire.Parse.appends 8056997196147903162

MojoGrimoire.Parse.dryRun 4306499214311671483
```
