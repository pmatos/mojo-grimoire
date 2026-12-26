import VersoManual
import MojoGrimoire.Parse.CalledOverloads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Overloads of the methods that the language calls: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isCalledName
*Definition: methods called without a name.* The language calls the methods with a special name
`__m__`, and `copy`, where the program writes an operator, a conversion or nothing at all.
:::

:::readable MojoGrimoire.Parse.exchanged MojoGrimoire.Parse.otherName MojoGrimoire.Parse.exchangedKeys MojoGrimoire.Parse.calledFirst
*Rule: the declaration that such a call runs.* `Int(x)`, `-x`, `Bool(x)` and `len(x)` give the method its
receiver alone. Of several declarations of the name they run the one that takes nothing else and
has no parameters in brackets, wherever it stands. A call that writes the name,
`x.__int__(3)`, chooses among all of them.

An operator between two values needs a second operand. A declaration of one without it, such as
`def __add__(self)`, is an error, which comes after those of the declarations before it.
:::

:::readable MojoGrimoire.Parse.withPlainCopies MojoGrimoire.Parse.withCalledFirst
*Rule: `copy` beside other methods of the name.* A struct that can be copied has a `copy` that takes the
receiver alone, `S(copy=self)`, also when it declares others with more parameters:

```
struct S(ImplicitlyCopyable):
    def copy(self, n: Int) -> Int: return n

s.copy()   # a copy of s
s.copy(3)  # 3
```
:::

```pins
MojoGrimoire.Parse.isCalledName 17020798223010395573

MojoGrimoire.Parse.exchanged 12633700023811794310

MojoGrimoire.Parse.otherName 11993842214214473574

MojoGrimoire.Parse.exchangedKeys 12862842831634346339

MojoGrimoire.Parse.calledFirst 5101256791065916582

MojoGrimoire.Parse.withPlainCopies 15820852645087647286

MojoGrimoire.Parse.withCalledFirst 5880734413484300999
```
