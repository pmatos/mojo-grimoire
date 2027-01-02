import VersoManual
import MojoGrimoire.Comptime.Lambdas
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions without a name: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.readLambda MojoGrimoire.Comptime.lambdaStep
*Rule: `lambda`.* `lambda (a: Int) {imm x} -> Int: e` is a function where it
stands, a closure as a `def` with this list is. Without a list it captures what it
uses by `imm`. When it captures nothing, and the list is empty or left out, it is
a plain function, and only then can it be a constant, as in
`comptime add = lambda (a: Int, b: Int) -> Int: a + b`. The type of each parameter
must be known. Its result is the value of its expression, so one declared `-> ref[x] Int` is
`typeMismatch`.

A `lambda` is a temporary value. Where a value is taken, in a variable, a field or a `var` argument, the closure is moved there
with all that it holds, which needs no copy.
:::

:::readable MojoGrimoire.Comptime.lambdaFor MojoGrimoire.Comptime.expectedOf
*Rule: a variable or a constant with a function type.* `lambda (a): e` takes the types that it
leaves out from the type of the variable or constant that it initializes, of the place that it is assigned to, or of the
result that it is returned as, also when this is a name of the function type. It is `invalidType` where nothing gives them.
:::

:::readable MojoGrimoire.Comptime.lambdaConstant?
*Rule: a `lambda` with parameters in brackets.* `lambda [n: Int](x: Int) -> Int: x + n` is a closure with parameters in brackets, also when it
captures nothing. As a constant it is a function of the program that has these parameters: after
`comptime add = lambda [n: Int](x: Int) -> Int: x + n`, `add[3](4)` is `7`. The list of captures may name a parameter in brackets, which captures nothing.
:::

```pins
MojoGrimoire.Comptime.lambdaStep 10976590450513485726

MojoGrimoire.Comptime.expectedOf 7713058078637482968

MojoGrimoire.Comptime.lambdaFor 757422298111150397

MojoGrimoire.Comptime.lambdaConstant? 8607479910213893438

MojoGrimoire.Comptime.readLambda 5313102039571662218
```
