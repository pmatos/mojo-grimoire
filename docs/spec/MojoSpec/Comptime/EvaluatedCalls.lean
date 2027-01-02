import VersoManual
import MojoGrimoire.Comptime.EvaluatedCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluated calls in types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.placedAs MojoGrimoire.Comptime.plainNumber MojoGrimoire.Comptime.Given MojoGrimoire.Comptime.boundValues MojoGrimoire.Comptime.evaluatedFunction?
*Definition: an evaluated function.* It is a function or a static method, also one of a struct with parameters in brackets, with
`@always_inline("builtin")`. Here its parameters and its result are integers,
flags or indices of `__mlir_type.index`. A call gives each parameter its value by place, by name or by default, those in
brackets too. A default value is read where the function stands.
:::

:::readable MojoGrimoire.Comptime.Sight MojoGrimoire.Comptime.Sight.function? MojoGrimoire.Comptime.Sight.struct? MojoGrimoire.Comptime.Sight.inside MojoGrimoire.Comptime.sightOf
*Rule: the scope of the call finds the function.* A function inside another may be an evaluated one, and it hides a
function of the file with its name, as a variable, a parameter or a constant does. The body of the function sees the names
around the function, and not those around the call:
```
@always_inline("builtin")
def low(n: Int) -> Int:
    return n & 3

@always_inline("builtin")
def twice(n: Int) -> Int:
    return low(n) * 2

def main():
    def low(n: Int) -> Int:
        return n + 100
    print(low(7), twice(7))
```
prints `107 6`. `Self.f(1)`, and `T.f(1)` of a parameter `T` that stands for a struct, name the static method of that struct.
:::

:::readable MojoGrimoire.Comptime.evaluatedIn MojoGrimoire.Comptime.namesIn MojoGrimoire.Comptime.evaluatedCalls MojoGrimoire.Comptime.evaluatedOutside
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

:::readable MojoGrimoire.Comptime.conditionClaim
*Definition: the claim of a condition.* It is what the condition says once its evaluated calls are replaced. A chain of
comparisons claims each of them. In the branch that `comptime if c` chooses, `c`
is known to hold, and in the other its opposite. After `comptime assert c`, `c`
is known.
:::

```pins
MojoGrimoire.Comptime.placedAs 7507263692841700956

MojoGrimoire.Comptime.plainNumber 2299152235671798

MojoGrimoire.Comptime.Given 7598506391345848890

MojoGrimoire.Comptime.boundValues 10926474391387529852

MojoGrimoire.Comptime.Sight 2148766416811575492

MojoGrimoire.Comptime.Sight.function? 16038489752955011673

MojoGrimoire.Comptime.Sight.struct? 17216564232630386349

MojoGrimoire.Comptime.Sight.inside 883369323336557043

MojoGrimoire.Comptime.sightOf 14090214904281218362

MojoGrimoire.Comptime.evaluatedOutside 7046760305412916690

MojoGrimoire.Comptime.evaluatedFunction? 11760074259497474269

MojoGrimoire.Comptime.evaluatedIn 11805752353738814042

MojoGrimoire.Comptime.namesIn 6812166051244423420

MojoGrimoire.Comptime.evaluatedCalls 7375805816225359277

MojoGrimoire.Comptime.conditionClaim 10348683468773387926
```
