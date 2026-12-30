import VersoManual
import MojoGrimoire.Comptime.Lambdas
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions without a name: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.lambdaStep
*Rule: `lambda`.* `lambda (a: Int) {imm x} -> Int: e` is a function where it
stands, a closure as a `def` with this list is. Without a list it captures what it
uses by `imm`. When it captures nothing, and the list is empty or left out, it is
a plain function, and only then can it be a constant, as in
`comptime add = lambda (a: Int, b: Int) -> Int: a + b`. The type of each parameter
must be known. Its result is the value of its expression, so one declared `-> ref[x] Int` is
`typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.withTypes MojoGrimoire.Comptime.expectedOf MojoGrimoire.Comptime.boundType MojoGrimoire.Comptime.typeFromArguments MojoGrimoire.Comptime.withLambdas MojoGrimoire.Comptime.calleesOf MojoGrimoire.Comptime.methodsOf
*Rule: the types of its parameters.* `lambda (a): e` takes the types that it
leaves out from the function type that is expected: that of the parameter that it
is an argument for, or the bound of its type, or that of the variable or constant that it
initializes, if this is `thin`. The parameter is one of any declaration that the call may run. If that type names a parameter in
brackets, the arguments before it say what this is: with `def g[T: Movable, F: def(T)](x: T, f: F)`, the
`a` of `g(1, lambda (a): print(a))` is an `Int`.
:::

:::readable MojoGrimoire.Comptime.withDefaultLambdas
*Rule: a lambda as a default value.* The parameters and the result of the `lambda` in
`def f(a: Int, g: def(Int) thin -> Int = lambda x: x + 1)` have the types that the parameter `g` gives.
:::

```pins
MojoGrimoire.Comptime.typeFromArguments 12529669291282881769

MojoGrimoire.Comptime.lambdaStep 13745795307498680712

MojoGrimoire.Comptime.withTypes 2408936219292815649

MojoGrimoire.Comptime.boundType 18168770067861048962

MojoGrimoire.Comptime.withLambdas 3147819319631380142

MojoGrimoire.Comptime.calleesOf 3130030537423448151

MojoGrimoire.Comptime.methodsOf 16665890604818181127

MojoGrimoire.Comptime.expectedOf 17303068386301213255

MojoGrimoire.Comptime.withDefaultLambdas 2267388816423084862
```
