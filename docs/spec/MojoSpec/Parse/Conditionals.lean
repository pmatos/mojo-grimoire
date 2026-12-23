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
and so is a call that gives a pointer to a value that no variable holds.
:::

:::readable MojoGrimoire.Parse.BodyScope.lower MojoGrimoire.Parse.BodyScope.choose MojoGrimoire.Parse.BodyScope.lowerAll MojoGrimoire.Parse.BodyScope.lowerPlace MojoGrimoire.Parse.BodyScope.comprehend MojoGrimoire.Parse.elementsOf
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
the same way, as the loops and tests that they stand for.
:::

:::readable MojoGrimoire.Parse.BodyScope.giveArm MojoGrimoire.Parse.madeByCall MojoGrimoire.Parse.BodyScope.typeOf
*Rule: the value of an arm.* An arm that names a place gives its value as an
assignment takes it: a variable at its last use moves, and any other place
is copied. This holds also where the conditional is only borrowed. The value
that a call or an operation makes in an arm, and one that converts, is moved
once into the value of the conditional.
A pointer in an arm takes the type of the conditional, which may point to more.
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

MojoGrimoire.Parse.BodyScope.typeOf 17220836924077996622

MojoGrimoire.Parse.Place.splits 11138560268885112235

MojoGrimoire.Parse.Expr.splits 12538533548095896126

MojoGrimoire.Parse.Expr.listSplits 1848707800825423231

MojoGrimoire.Parse.BodyScope.lower 12682581685183430119


MojoGrimoire.Parse.BodyScope.lowerAll 6652001902100048789

MojoGrimoire.Parse.BodyScope.lowerPlace 13564367771405892171

MojoGrimoire.Parse.elementsOf 4948928353019047182

MojoGrimoire.Parse.BodyScope.choose 1370554573176704257

MojoGrimoire.Parse.BodyScope.giveArm 1250168799972158015

MojoGrimoire.Parse.madeByCall 6748596588528376571

MojoGrimoire.Parse.BodyScope.comprehend 12931992842747723470

MojoGrimoire.Parse.emptyValue 5802110229557791313

MojoGrimoire.Parse.appends 8056997196147903162

MojoGrimoire.Parse.dryRun 4306499214311671483

```
