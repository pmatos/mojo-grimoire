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

:::readable MojoGrimoire.Comptime.leavesTypes MojoGrimoire.Comptime.withTypes MojoGrimoire.Comptime.expectedOf
*Rule: the types that it leaves out.* A `lambda` that writes the types of all its parameters and of
its result stands by itself. Any other takes what it leaves out from the function type that is expected: that of the
parameter that it is an argument for, or the bound of its type, or that of the variable or constant that it
initializes, if this is `thin`.

- A parameter without a type has the type and the convention of the one at its place there.
- Without `->`, its value converts to the result there: where `def(Int) -> Float64` is
  expected, `lambda (a): 1` gives `1.0`. Where the result is `None` or a reference, the
  type is that of the value, which then does not fit.
- Without `raises`, it may raise what that type may.
:::

:::readable MojoGrimoire.Comptime.withDefaultLambdas
*Rule: a lambda as a default value.* The parameters and the result of the `lambda` in
`def f(a: Int, g: def(Int) thin -> Int = lambda x: x + 1)` have the types that the parameter `g` gives.
:::

```pins
MojoGrimoire.Comptime.leavesTypes 3209345176510185882

MojoGrimoire.Comptime.lambdaStep 13745795307498680712

MojoGrimoire.Comptime.withTypes 5450859148258346710

MojoGrimoire.Comptime.expectedOf 17303068386301213255

MojoGrimoire.Comptime.withDefaultLambdas 2267388816423084862
```
