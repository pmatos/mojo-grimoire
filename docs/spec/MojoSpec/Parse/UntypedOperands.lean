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

:::readable MojoGrimoire.Parse.TyEnv.rightOperand MojoGrimoire.Parse.TyEnv.updateOperand
*Rule: what an operator expects of its right operand.* A member has the type of the
parameter ({name}`MojoGrimoire.Parse.besideMember`). A literal in braces beside a dictionary, a set or a vector
takes its type; one that does not fit keeps a type of its own, which the operator does not
take. Braces with names have the type of a parameter whose initializer takes them, and a list literal
that holds a member has the type of the left operand. After `x += e`, the parameter is that of the method that
changes `x` in place.
:::

```pins
```
