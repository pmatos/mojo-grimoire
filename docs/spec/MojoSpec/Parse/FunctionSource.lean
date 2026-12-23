import VersoManual
import MojoGrimoire.Parse.FunctionSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of the prelude" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.chosenSource MojoGrimoire.Parse.chosenBoolSource
*Rule: `min` and `max` of two numbers.* They give the smaller or the larger
one. A NaN loses against a number, wherever it stands. Of two values of
`Bool`, `min` is `and` and `max` is `or`.
:::

:::readable MojoGrimoire.Parse.sameParams MojoGrimoire.Parse.scanSource
*Rule: `min` and `max` of anything else.* The result starts as a copy of the
first argument. For each later argument $`y` in turn, `min` asks `y < result`
and `max` asks `y > result`. When that holds, the old result is destroyed and
$`y` is copied in its place. The call returns one more copy, and the scan's
own is destroyed. So the first of equal values wins, and among three or more
numbers a NaN stays when it comes first and is skipped otherwise.
:::

:::readable MojoGrimoire.Parse.absSource MojoGrimoire.Parse.unsignedAbsSource MojoGrimoire.Parse.structAbsSource
*Rule: `abs`.* The magnitude of a number has the number's type, so the least
integer of a type with a sign is its own `abs`. For a struct, `abs(x)` is
`x.__abs__()`.
:::

:::readable MojoGrimoire.Parse.roundFloatSource MojoGrimoire.Parse.roundIntSource
*Rule: `round`.* The result has the type of the number.

- `round(x)` of a floating-point number is the nearest whole number, and
  the even one of two.
- `round(x, n)` is `round(x * p) / p` with `p = 10 ** n`, each step
  rounded.
- An integer is its own `round` for $`n \ge 0`. For a negative $`n` it
  becomes `i - i % m` with `m = 10 ** -n` in the integer's type, which rounds
  down. Where `m` wraps to 0, the result is `i`.
:::

:::readable MojoGrimoire.Parse.divmodIntSource MojoGrimoire.Parse.divmodFloatSource
*Rule: `divmod`.* Of two integers it is the pair `(x // y, x % y)`, and
`(0, 0)` when $`y` is 0. Of two floating-point numbers the second part is
`x % y`. The first is $`\mathit{trunc}(x / y)`, less 1 when the second is not
0 and exactly one of the numbers is negative.
:::

:::readable MojoGrimoire.Parse.powModSource
*Rule: `pow` with a modulus.* The result is the power by a modulus of the
section on functions of numbers. Where there is none, the program ends at run
time.
:::

:::readable MojoGrimoire.Parse.swapSource
*Rule: `swap(a, b)`.* The value of $`a` is moved out, that of $`b` into
$`a`, and the first one into $`b`. Nothing is copied or destroyed.
:::

:::readable MojoGrimoire.Parse.anySource MojoGrimoire.Parse.anyNumberSource
*Rule: `any` and `all`.* They test the elements in order and stop at the
first that decides. Of nothing, `any` is `False` and `all` is `True`. One
number is its own truth value.
:::

:::readable MojoGrimoire.Parse.digitBase? MojoGrimoire.Parse.digitsSource
*Rule: `hex`, `bin` and `oct`.* They write a `-` for a negative integer, then
`0x`, `0b` or `0o`, then the digits of its magnitude in the base 16, 2 or 8.
:::

:::readable MojoGrimoire.Parse.chrSource MojoGrimoire.Parse.codepointNames
*Rule: `chr`.* `chr(n)` is the text of the codepoint with the number $`n`. For a number
that names no codepoint the program ends at run time.
:::

:::readable MojoGrimoire.Parse.functionSource MojoGrimoire.Parse.functionNames MojoGrimoire.Parse.functionDecl
*Definition: the declarations of a function.* A program declares each of
these functions once for each list of types that it calls it with, and the
types of the arguments choose the text.
:::

```pins

MojoGrimoire.Parse.chosenSource 739328995697151343

MojoGrimoire.Parse.chosenBoolSource 7633366897335010590

MojoGrimoire.Parse.sameParams 13070997867400382061

MojoGrimoire.Parse.scanSource 3672886465590826148

MojoGrimoire.Parse.absSource 575369141849088449

MojoGrimoire.Parse.unsignedAbsSource 14509911019654257145

MojoGrimoire.Parse.structAbsSource 17233507916644609885

MojoGrimoire.Parse.roundFloatSource 7343783056562794974

MojoGrimoire.Parse.roundIntSource 9501461926108725999

MojoGrimoire.Parse.divmodIntSource 13243729801340960088

MojoGrimoire.Parse.divmodFloatSource 1279342043085882922

MojoGrimoire.Parse.powModSource 8522002385169847501

MojoGrimoire.Parse.swapSource 11359032394921074526

MojoGrimoire.Parse.anySource 5473450427559128033

MojoGrimoire.Parse.anyNumberSource 9619694645650749108

MojoGrimoire.Parse.digitBase? 6212516099162417371

MojoGrimoire.Parse.digitsSource 7464612149643390419

MojoGrimoire.Parse.functionSource 14234637686683437454

MojoGrimoire.Parse.functionNames 10476349522798101431

MojoGrimoire.Parse.functionDecl 9256700898065101632

MojoGrimoire.Parse.chrSource 15225176054275583755

MojoGrimoire.Parse.codepointNames 18009150602661141558
```
