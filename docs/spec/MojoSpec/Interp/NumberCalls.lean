import VersoManual
import MojoGrimoire.Interp.NumberCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.numberResult
*Definition: the value of a function of numbers.* A function of
floating-point numbers is computed exactly and rounded once to their type, but for
`next`, whose result needs no rounding, and
`exp`, `log`, `sin` and `cos`, which have a section of their own. The
digits are a `String`, a function of the bits of an integer has a result of its
type, and a power by a modulus has the type of
its base.
:::

:::readable MojoGrimoire.Interp.indexCall? MojoGrimoire.Interp.indexValue
*Rule: an operation on indices.* An operation of inline MLIR gives its result on the numbers of its operands. Where it
has none, a run has no meaning here, and a function that runs while the program is built fails. `sizeof` is 64 as
the program runs, and has no result before.
:::

:::readable MojoGrimoire.Interp.stopCode?
*Definition: the end of the program.* The function that ends the program gives
no value but a code, its argument.
:::

:::readable MojoGrimoire.Interp.atomicStep?
*Definition: the steps of an atomic value.* The hidden functions `enter` and
`leave` stand around each operation on an atomic value, and `fence` is that of
the library.
:::

```pins
MojoGrimoire.Interp.numberResult 8758232269264211685

MojoGrimoire.Interp.stopCode? 3172077726084565445

MojoGrimoire.Interp.atomicStep? 2647858503118280389

MojoGrimoire.Interp.indexCall? 11066499702989441759

MojoGrimoire.Interp.indexValue 8887681865500776860
```
