import VersoManual
import MojoGrimoire.Parse.Lowering
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements before a statement" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Lowering MojoGrimoire.Parse.LowerM MojoGrimoire.Parse.BodyScope.emitBefore MojoGrimoire.Parse.BodyScope.emit MojoGrimoire.Parse.asBlock MojoGrimoire.Parse.hiddenName MojoGrimoire.Parse.BodyScope.heldValue MojoGrimoire.Parse.BodyScope.typeOf
*Definition: statements before a statement.* A statement may stand for some
statements that run before it, with hidden variables that hold their values,
and then for itself, with a hidden variable moved in place of an expression.
:::

:::readable MojoGrimoire.Parse.Place.splits MojoGrimoire.Parse.Expr.splits MojoGrimoire.Parse.Expr.listSplits
*Definition: what holds a conditional.* An expression makes the value of a
conditional when it is one, or when one of its parts is, unless the
conditional is a reference to one of two places. A chain of comparisons makes
its value in the same way.
:::

:::readable MojoGrimoire.Parse.elementsOf MojoGrimoire.Parse.BodyScope.twoUses MojoGrimoire.Parse.BodyScope.keepSecond MojoGrimoire.Parse.BodyScope.literalChain?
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

:::readable MojoGrimoire.Parse.BodyScope.assignTo
*Rule: an assignment inside an expression.* `x := e` does what the statement
`x = e` does, and its value is then $`x`. So a type kept in memory is not
copied, and a later operand that changes $`x` changes the value too. For a type
passed by value, such as `Int`, the value is the one that was assigned. $`x`
must exist, for `:=` declares nothing, and it may be uninitialized before.
:::

:::readable MojoGrimoire.Parse.valueConditional? MojoGrimoire.Parse.BodyScope.typeInPlace? MojoGrimoire.Parse.storesDirectly
*Definition: storage for a conditional.* The value of a conditional can be
made where the statement puts it when it has a type other than `None`, which
is the one expected if there is one, and when an assignment stores into the
place directly: a variable, what a returned reference points to, or a field or
an element of one that no setter writes and whose index runs no call.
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

MojoGrimoire.Parse.Lowering 3543609504857354990

MojoGrimoire.Parse.LowerM 7275428072462822051

MojoGrimoire.Parse.BodyScope.emit 2252423798304927725

MojoGrimoire.Parse.asBlock 8552253758788383092

MojoGrimoire.Parse.hiddenName 1428133267957771077

MojoGrimoire.Parse.BodyScope.heldValue 7175709301072156641

MojoGrimoire.Parse.BodyScope.typeOf 17220836924077996622

MojoGrimoire.Parse.Place.splits 2223135900283777243

MojoGrimoire.Parse.Expr.splits 14330409079122059266

MojoGrimoire.Parse.Expr.listSplits 1848707800825423231

MojoGrimoire.Parse.elementsOf 4948928353019047182

MojoGrimoire.Parse.BodyScope.hoist 624809244110088739

MojoGrimoire.Parse.BodyScope.hoistAll 15250866209090071352

MojoGrimoire.Parse.BodyScope.hoistPlace 8699567560298681672

MojoGrimoire.Parse.BodyScope.save 8539118517495995550

MojoGrimoire.Parse.BodyScope.giveArm 15209844368666801602

MojoGrimoire.Parse.madeByCall 6748596588528376571

MojoGrimoire.Parse.BodyScope.beforeConversions 1425067089864353531

MojoGrimoire.Parse.BodyScope.lowerCall 10375299062173723240

MojoGrimoire.Parse.BodyScope.emitBefore 15015681054241055662

MojoGrimoire.Parse.emptyValue 5802110229557791313

MojoGrimoire.Parse.appends 8056997196147903162

MojoGrimoire.Parse.dryRun 4306499214311671483

MojoGrimoire.Parse.BodyScope.twoUses 12769924044181546148

MojoGrimoire.Parse.BodyScope.keepSecond 16097748303618103375

MojoGrimoire.Parse.BodyScope.literalChain? 17061122898780990675
```
