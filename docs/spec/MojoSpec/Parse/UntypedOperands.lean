import VersoManual
import MojoGrimoire.Parse.UntypedOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operands with no type of their own" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.namesValues MojoGrimoire.Parse.takesOperandType MojoGrimoire.Parse.bracedValues MojoGrimoire.Parse.changesInPlace MojoGrimoire.Parse.choosesMethod
*Definition: an operand with no type of its own.* A member `.c`, braces with names `{x=1}` and a
list literal that holds one take the type of the parameter that the method of the operator has. A
literal, the equality of a text and the power of a number have several methods for an operator, so
none of them gives the operand a type.
:::

:::readable MojoGrimoire.Parse.untypedOperand? MojoGrimoire.Parse.untypedRight?
*Rule: an operand that finds no type.* What the type on the left lacks comes first, so an operand
with no type gives the error that a number in its place gives:

```
print([1] + .MAX)     # missingMethod, as [1] + 1
print("a" + .MAX)     # noMatchingMethod: a text has several methods
print(True + {n=1})   # missingMethod
print(1.5 * {n=1})    # noMatchingMethod: so does a literal
```

An unknown name inside the braces comes before all this. Beside `and` and `or` no type is expected.
:::

:::readable MojoGrimoire.Parse.TyEnv.rightOperand MojoGrimoire.Parse.openOperand MojoGrimoire.Parse.TyEnv.openOperation? MojoGrimoire.Parse.TyEnv.updateOperand
*Rule: what an operator expects of its right operand.* A member has the type of the
parameter (`besideMember`), and so has a literal in braces (`operandBeside`). Braces with names have the type of a parameter whose initializer takes them, and a list literal
that holds a member has the type of the left operand. After `x += e`, the parameter is that of the method that
changes `x` in place.
Where the struct has several declarations of the method, braces and a list literal on the right
wait for the choice among them, as an argument of any call of overloads does: with `__mul__(self,
o: Self)` and `__mul__(self, o: Float32)`, `p * {2}` is `ambiguousCall` when `{2}` can make both.
:::

```pins

MojoGrimoire.Parse.namesValues 1734843245522314636

MojoGrimoire.Parse.takesOperandType 16188925402335507687

MojoGrimoire.Parse.bracedValues 4784853806548052002

MojoGrimoire.Parse.changesInPlace 5992144807470847223

MojoGrimoire.Parse.choosesMethod 6137816362840241252

MojoGrimoire.Parse.untypedOperand? 7275665585492618379

MojoGrimoire.Parse.untypedRight? 6769180333144785390

MojoGrimoire.Parse.TyEnv.rightOperand 19550067965498120

MojoGrimoire.Parse.TyEnv.updateOperand 1894022467261779322

MojoGrimoire.Parse.openOperand 1595411696506174035

MojoGrimoire.Parse.TyEnv.openOperation? 17570386975861732189
```
