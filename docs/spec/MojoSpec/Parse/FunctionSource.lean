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

:::readable MojoGrimoire.Parse.absSource MojoGrimoire.Parse.unsignedAbsSource MojoGrimoire.Parse.structMethodSource
*Rule: `abs`.* The magnitude of a number has the number's type, so the least
integer of a type with a sign is its own `abs`. For a struct, `abs(x)` is
`x.__abs__()`, and `round(x)` is `x.__round__()`.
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

:::readable MojoGrimoire.Parse.uncheckedSource
*Rule: `assert`.* `assert c, m` evaluates the `Bool` $`c` and the message
$`m`, and does nothing with them: a program runs with its asserts off. So
`assert False` ends no path.
:::

:::readable MojoGrimoire.Parse.chrSource MojoGrimoire.Parse.codepointNames
*Rule: `chr`.* `chr(n)` is the text of the codepoint with the number $`n`. For a number
that names no codepoint the program ends at run time.
:::

:::readable MojoGrimoire.Parse.indexSource MojoGrimoire.Parse.ownIndexer
*Rule: `index`.* `index(x)` is the number that `x` stands for as a subscript, an `Int`. An
integer of any type is converted as `Int(x)` does, so `index(UInt64.MAX)` is `-1`. A
floating-point number or a vector of more lanes is `violatedConstraint`, and a value
that is no `Indexer`, as a `Bool` is none, `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.holdSource
*Holding values.* The values of the holes of a t-string that a variable holds
are kept together: none of them dies before the last use of the t-string. A
function of all these values, which only borrows them and does nothing, gives this use.
:::

:::readable MojoGrimoire.Parse.exitSource
*Rule: `exit(code)`.* The program ends at once with the code `Int(code)`. The
rest of the text is there for its type alone, and never runs.
:::

:::readable MojoGrimoire.Parse.prefetchSource
*Rule: `prefetch(p)`.* It does nothing that a program can see. It is a use of
the pointer $`p`, so the target lives until then, and it does not read what is
behind $`p`.
:::

:::readable MojoGrimoire.Parse.blockSource? MojoGrimoire.Parse.functionSource MojoGrimoire.Parse.functionNames MojoGrimoire.Parse.functionDecl
*Definition: the declarations of a function.* A program declares each of
these functions once for each list of types that it calls it with, and the
types of the arguments choose the text. The functions on memory have these:

- `unsafe_memcpy` and `unsafe_memmove` copy memory, `unsafe_memset` and
  `unsafe_memset_zero` fill it, and `unsafe_memcmp` compares it;
- `unsafe_destroy_n` destroys `count` values, the first one first;
- `unsafe_uninit_move_n` and `unsafe_uninit_copy_n` move or copy values one by one to
  places that hold none, from the first, or from the last when the two overlap and the
  destination comes later;
- `p.swap_pointees(q)` moves the value of $`p` out, moves that of $`q` there, and then moves
  the first to $`q`;
- `forget_deinit(v^)` ends a variable and runs no destructor.
:::

```pins
MojoGrimoire.Parse.structMethodSource 10346399228744555661
MojoGrimoire.Parse.chosenSource 9553497476654679987

MojoGrimoire.Parse.chosenBoolSource 12271746440169155701

MojoGrimoire.Parse.sameParams 6969197858973122232

MojoGrimoire.Parse.scanSource 4690197610915948976

MojoGrimoire.Parse.absSource 12588228214878088044

MojoGrimoire.Parse.unsignedAbsSource 7173576492774116978

MojoGrimoire.Parse.roundFloatSource 12007556319110194457

MojoGrimoire.Parse.roundIntSource 17806125571543206945

MojoGrimoire.Parse.divmodIntSource 11603997244745596893

MojoGrimoire.Parse.divmodFloatSource 1031877933550215171

MojoGrimoire.Parse.powModSource 4376991621382053510

MojoGrimoire.Parse.swapSource 6767576738345501328

MojoGrimoire.Parse.anySource 15795286091395902293

MojoGrimoire.Parse.anyNumberSource 17434456286027298698

MojoGrimoire.Parse.digitBase? 13796706923503780223

MojoGrimoire.Parse.digitsSource 9385169948393357280

MojoGrimoire.Parse.functionSource 4403472801933593361

MojoGrimoire.Parse.functionNames 12918740780902136247

MojoGrimoire.Parse.functionDecl 5398839284471694661

MojoGrimoire.Parse.chrSource 695975392353660349

MojoGrimoire.Parse.codepointNames 16754841639015635

MojoGrimoire.Parse.exitSource 1237611985396900545

MojoGrimoire.Parse.prefetchSource 16832423821685109866

MojoGrimoire.Parse.uncheckedSource 18007074825993123061

MojoGrimoire.Parse.holdSource 2195033726228239033

MojoGrimoire.Parse.blockSource? 12920676881849052684

MojoGrimoire.Parse.indexSource 12496509701510274256

MojoGrimoire.Parse.ownIndexer 16043002710252240438
```
