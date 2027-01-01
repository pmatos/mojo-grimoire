import VersoManual
import MojoGrimoire.Comptime.EvaluatedCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluated calls in types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.placedAs MojoGrimoire.Comptime.plainNumber MojoGrimoire.Comptime.boundValues MojoGrimoire.Comptime.evaluatedFunction?
*Definition: an evaluated function.* It is a function or a static method, also one of a struct with parameters in brackets, with
`@always_inline("builtin")`. Here its parameters and its result are integers,
flags or indices of `__mlir_type.index`. A call gives each parameter its value by place, by name or by default, those in
brackets too.
:::

:::readable MojoGrimoire.Comptime.evaluatedIn MojoGrimoire.Comptime.namesIn MojoGrimoire.Comptime.evaluatedCalls
*Rule: its call is its body.* In a type, a constant or a claim, a call of an evaluated function
is what its body returns, with the arguments in place of the parameters. The call of any
other function is opaque, and equals only the same call. A parameter in brackets that is a type
has no value there, and neither has a constant of the body that is one:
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

MojoGrimoire.Comptime.plainNumber 2299152235671798

MojoGrimoire.Comptime.boundValues 4788620665683949369

MojoGrimoire.Comptime.evaluatedFunction? 8370976195033347972

MojoGrimoire.Comptime.evaluatedIn 3092132210724861213

MojoGrimoire.Comptime.namesIn 6812166051244423420

MojoGrimoire.Comptime.evaluatedCalls 10568819584830394781
```
