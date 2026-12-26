import VersoManual
import MojoGrimoire.Parse.OperatorPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The place of an operator: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.operatorPlaces MojoGrimoire.Parse.operandFunction MojoGrimoire.Parse.operandSource MojoGrimoire.Parse.placedMethod MojoGrimoire.Parse.placedCopy MojoGrimoire.Parse.symbolColumns
*Rule: the place of an operator.* The method of an operator with two operands may ask for the
place of its call as any function that is always inlined may. The place is the line and the column of the
operator, also where the right operand has the method:

```
from std.reflection import call_location

struct S:
    var n: Int

    def __init__(out self):
        self.n = 1

    @inline(.always)
    def __add__(self, o: Int) -> Int:
        return call_location().column()

def main():
    var s = S()
    print(s + 3)  # 13
```

Columns count bytes, so `é` counts for two. The place is not known here for a comparison
in a chain after the first one, for an operand `x^`, for an operator in a constant or a
default value, and for a call that the program writes itself, `s.__add__(3)`. Neither is it for
the other methods that the language calls: those of signs, subscripts, calls of a value,
`+=`, `in`, tests and loops.
:::

:::readable MojoGrimoire.Parse.operandLength MojoGrimoire.Parse.leveledOperators MojoGrimoire.Parse.powerLevel MojoGrimoire.Parse.functionLength
*Definition: the operands of an operator.* The left operand goes back to an operator that binds
less closely, to a word such as `return` or `and`, or to an open bracket. The right one
goes on up to an operator that binds as closely or less. So in `a * b + c` the operands of `+` are
`a * b` and $`c`. Comparisons bind least, then `|`, `^`, `&`, the shifts, `+` and `-`, the
products and quotients, a sign, and `**` most.
:::

```pins
MojoGrimoire.Parse.operatorPlaces 14635271414785151713

MojoGrimoire.Parse.operandFunction 13421830183417239984

MojoGrimoire.Parse.operandSource 12243626842734772619

MojoGrimoire.Parse.placedMethod 13925525296445085356

MojoGrimoire.Parse.placedCopy 547761947850232625

MojoGrimoire.Parse.symbolColumns 8134493494104019709

MojoGrimoire.Parse.operandLength 8113242523301194808

MojoGrimoire.Parse.leveledOperators 4708991567655490020

MojoGrimoire.Parse.powerLevel 10291615943655938946

MojoGrimoire.Parse.functionLength 1845161260889494071
```
