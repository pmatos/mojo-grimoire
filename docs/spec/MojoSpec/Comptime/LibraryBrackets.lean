import VersoManual
import MojoGrimoire.Comptime.LibraryBrackets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Comptime.LibraryBrackets` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Library calls with brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.repeatedLength MojoGrimoire.Comptime.repeatCall?
*Rule: `a^.repeat[k]()`.* The number $`k` is a constant of the type `Int`, by position or as `n=k`, and it must be shown to be above zero:
one that is not is a `violatedConstraint`, and one that the facts in scope leave open an `unprovenConstraint`. The call takes no arguments.
The length of the result is the product of $`k` and the length of $`a`.
:::

:::readable MojoGrimoire.Comptime.hashBrackets?
*Rule: the type of a hasher in brackets.* `x.__hash__[H](h)` is `x.__hash__(h)` for a value `x` of a type of the
library, as `h` has the type $`H` already. A type that is no `Hasher` is a `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.typedCallee MojoGrimoire.Comptime.libraryBrackets?
*Definition: constants in brackets.* The methods of a variant take types, and `get` of a static tuple takes a number. Each constant is replaced by
its value.
:::

:::readable MojoGrimoire.Comptime.tableMaker?
*Rule: a table made from keywords.* In `Dict[Key, Int](capacity=3)` the type is read as anywhere else, so
`Key` may be a type of the program.
:::

:::readable MojoGrimoire.Comptime.staticInit?
*Rule: the initializer of a static tuple by its name.* `StaticTuple[T, n].__init__(a, b)` is `StaticTuple[T, n](a, b)`. With the elements in
brackets there must be $`n` of them, or the instantiation fails.
:::

:::readable MojoGrimoire.Comptime.endingLambda
*Rule: a `lambda` that ends elements.* In `xs^.deinit_with(lambda x: …)` the parameter is a `read` parameter of the type of an element.
:::

:::readable MojoGrimoire.Comptime.endsByConstant
*Rule: a function that is a compile-time parameter.* In `def f[g: def(var Int) thin -> None](var xs: List[Int])` the
call `xs^.deinit_with(g)` is a `typeMismatch`, as it is with a variable that holds a function.
:::

:::readable MojoGrimoire.Comptime.arrayFrom? MojoGrimoire.Comptime.libraryCall?
*Rule: an array from a function.* In `Array[T, n](fill_with=lambda i: e)` the parameter is an `Int` and the result is of the type $`T`. A function
with a parameter in brackets does not fit `fill_with`. `Array[T, n](fill_with_unrolled=f)` has the elements `f[0]()` to `f[n - 1]()`, made in
order. `Index[dtype=d](a, b)` is a list of indices with numbers of the type $`d`.
:::

```pins
MojoGrimoire.Comptime.repeatedLength 2946978842387913944

MojoGrimoire.Comptime.repeatCall? 238457259026041507

MojoGrimoire.Comptime.libraryBrackets? 4385960141655880366

MojoGrimoire.Comptime.staticInit? 15661106575865465724

MojoGrimoire.Comptime.endingLambda 15197861210385795959

MojoGrimoire.Comptime.arrayFrom? 7529689596949766232

MojoGrimoire.Comptime.libraryCall? 4826740389043622118
MojoGrimoire.Comptime.hashBrackets? 5192028903384810133

MojoGrimoire.Comptime.typedCallee 2215294998085624320

MojoGrimoire.Comptime.tableMaker? 15074668533314290580

MojoGrimoire.Comptime.endsByConstant 1403477470679862060
```
