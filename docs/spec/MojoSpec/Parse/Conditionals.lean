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

:::readable MojoGrimoire.Parse.Lowering MojoGrimoire.Parse.LowerM MojoGrimoire.Parse.BodyScope.emitBefore MojoGrimoire.Parse.BodyScope.emit MojoGrimoire.Parse.asBlock MojoGrimoire.Parse.hiddenName MojoGrimoire.Parse.BodyScope.heldValue MojoGrimoire.Parse.BodyScope.typeOf
*Definition: statements before a statement.* A statement may stand for some
statements that run before it, with hidden variables that hold their values,
and then for itself, with a hidden variable moved in place of an expression.
:::

:::readable MojoGrimoire.Parse.Place.splits MojoGrimoire.Parse.Expr.splits MojoGrimoire.Parse.Expr.listSplits
*Definition: what holds a conditional.* An expression makes the value of a
conditional when it is one, or when one of its parts is, unless the
conditional is a reference to one of two places.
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

:::readable MojoGrimoire.Parse.dryRun
*Rule: evaluating a comprehension.* A comprehension is a hidden variable and the
statements that it abbreviates, which run before the statement that holds it.
`[e for x in xs if c]` is

```
var h = X()
for x in xs:
    if c:
        h.append(e)
```

where `X` is the type that the comprehension builds. `{e for x in xs if c}` calls
`h.add(e)` instead, and `{k: v for x in xs if c}` is `h[k] = v`, which evaluates
the key before the value and gives a key that is there already the later value.
The clauses nest in the order of the text. An element, a key or a value `[]` is
`invalidType`, whatever is expected. The parameter of a call, an operand, an arm
of a conditional and the element of another comprehension expect no type.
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

MojoGrimoire.Parse.Expr.splits 1944356369904768630

MojoGrimoire.Parse.Expr.listSplits 1848707800825423231

MojoGrimoire.Parse.BodyScope.lower 3240708104094938943

MojoGrimoire.Parse.BodyScope.lowerAll 6652001902100048789

MojoGrimoire.Parse.BodyScope.lowerPlace 10040607415574876062

MojoGrimoire.Parse.elementsOf 4948928353019047182

MojoGrimoire.Parse.BodyScope.hoist 624809244110088739

MojoGrimoire.Parse.BodyScope.hoistAll 15250866209090071352

MojoGrimoire.Parse.BodyScope.hoistPlace 8699567560298681672

MojoGrimoire.Parse.BodyScope.save 8539118517495995550

MojoGrimoire.Parse.BodyScope.choose 1370554573176704257

MojoGrimoire.Parse.BodyScope.giveArm 15209844368666801602

MojoGrimoire.Parse.madeByCall 6748596588528376571

MojoGrimoire.Parse.BodyScope.beforeConversions 1425067089864353531

MojoGrimoire.Parse.BodyScope.lowerCall 10375299062173723240

MojoGrimoire.Parse.BodyScope.emitBefore 15015681054241055662

MojoGrimoire.Parse.BodyScope.comprehend 11536473596061054128

MojoGrimoire.Parse.dryRun 4306499214311671483
```
