import VersoManual
import MojoGrimoire.Comptime.EvaluatedCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluated calls in types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.placedAs MojoGrimoire.Comptime.plainNumber MojoGrimoire.Comptime.boundValues MojoGrimoire.Comptime.evaluatedFunction?
*Definition: an evaluated function.* It is a function or a static method with
`@always_inline("builtin")`. Here its parameters and its result are integers or
flags. A call gives each parameter its value by place, by name or by default, those in
brackets too.
:::

:::readable MojoGrimoire.Comptime.evaluatedIn MojoGrimoire.Comptime.namesIn MojoGrimoire.Comptime.evaluatedCalls
*Rule: its call is its body.* In a type, a constant or a claim, a call of an evaluated function
is what its body returns, with the arguments in place of the parameters. The call of any
other function is opaque, and equals only the same call:
```
@always_inline("builtin")
def two_more(n: Int) -> Int:
    return n + 2

var a: Array[Int, two_more(1)] = [1, 2, 3]
```
Without the decorator the last line is `noMatchingInit`, though the function gives the same
number.
:::

```pins

MojoGrimoire.Comptime.placedAs 7507263692841700956

MojoGrimoire.Comptime.plainNumber 11575149507276501576

MojoGrimoire.Comptime.boundValues 6262120339421496352

MojoGrimoire.Comptime.evaluatedFunction? 2738553539403529589

MojoGrimoire.Comptime.evaluatedIn 10151331571018435578

MojoGrimoire.Comptime.namesIn 14595053690775510372

MojoGrimoire.Comptime.evaluatedCalls 10568819584830394781
```
