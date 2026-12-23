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

:::readable MojoGrimoire.Parse.Lowering MojoGrimoire.Parse.LowerM MojoGrimoire.Parse.BodyScope.emit MojoGrimoire.Parse.asBlock MojoGrimoire.Parse.hiddenName MojoGrimoire.Parse.BodyScope.heldValue MojoGrimoire.Parse.BodyScope.typeOf
*Definition: statements before a statement.* A statement may stand for some
statements that run before it, with hidden variables that hold their values,
and then for itself, with a hidden variable moved in place of an expression.
:::

:::readable MojoGrimoire.Parse.Place.splits MojoGrimoire.Parse.Expr.splits MojoGrimoire.Parse.Expr.listSplits
*Definition: what holds a conditional.* An expression makes the value of a
conditional when it is one, or when one of its parts is, unless the
conditional is a reference to one of two places.
:::

:::readable MojoGrimoire.Parse.BodyScope.lower MojoGrimoire.Parse.BodyScope.choose MojoGrimoire.Parse.BodyScope.lowerAll MojoGrimoire.Parse.BodyScope.lowerPlace MojoGrimoire.Parse.elementsOf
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
before their `typeMismatch`.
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

:::readable MojoGrimoire.Parse.BodyScope.keepPlace MojoGrimoire.Parse.BodyScope.keepValues
*Rule: values that a pointer keeps.* When a call returns a pointer to an
argument that no variable holds, or `Pointer(to=e)` is made of such a value, the
statement first puts the value in a hidden variable. The arguments before it are
evaluated before it.
:::

:::readable MojoGrimoire.Parse.BodyScope.giveArm MojoGrimoire.Parse.madeByCall
*Rule: the value of an arm.* An arm that names a place gives its value as an
assignment takes it: a variable at its last use moves, and any other place
is copied. This holds also where the conditional is only borrowed. The value
that a call or an operation makes in an arm, and one that converts, is moved
once into the value of the conditional.
:::

```pins

MojoGrimoire.Parse.Lowering 3543609504857354990

MojoGrimoire.Parse.LowerM 5560227691987731777

MojoGrimoire.Parse.BodyScope.emit 3580732752006001601

MojoGrimoire.Parse.asBlock 13642643992473714485

MojoGrimoire.Parse.hiddenName 18297437146804181376

MojoGrimoire.Parse.BodyScope.heldValue 9231015500939758342

MojoGrimoire.Parse.BodyScope.typeOf 14370748153185049030

MojoGrimoire.Parse.Place.splits 2965314387727660375

MojoGrimoire.Parse.Expr.splits 5028335161249672367

MojoGrimoire.Parse.Expr.listSplits 8410044191830310450

MojoGrimoire.Parse.BodyScope.lower 705911233327135487

MojoGrimoire.Parse.BodyScope.lowerAll 15495700667113812473

MojoGrimoire.Parse.BodyScope.lowerPlace 16078778916090895311

MojoGrimoire.Parse.elementsOf 18421200779665375937

MojoGrimoire.Parse.BodyScope.hoist 6468757263653554638

MojoGrimoire.Parse.BodyScope.hoistAll 7932756636395517359

MojoGrimoire.Parse.BodyScope.hoistPlace 15663321673387221941

MojoGrimoire.Parse.BodyScope.save 18077911169279587948

MojoGrimoire.Parse.BodyScope.choose 12431289161264847014

MojoGrimoire.Parse.BodyScope.giveArm 7461425448927772504

MojoGrimoire.Parse.madeByCall 10553371875574522610

MojoGrimoire.Parse.BodyScope.beforeConversions 3707964554064580653

MojoGrimoire.Parse.BodyScope.lowerCall 12221181611562895207

MojoGrimoire.Parse.BodyScope.keepPlace 0

MojoGrimoire.Parse.BodyScope.keepValues 0
```
