import VersoManual
import MojoGrimoire.Comptime.ReducedConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constants where nothing is computed: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Comptime.Reduced MojoGrimoire.Comptime.Reduced.placed MojoGrimoire.Comptime.convertedKind? MojoGrimoire.Comptime.reducedOperation
*Definition: what an expression is there.* It is a number, given by its normal form, or a struct with its fields. The
result of an operation on two known indices is that of a known call, and an operation without a result is unknown.
:::

:::readable MojoGrimoire.Comptime.reduced MojoGrimoire.Comptime.reducedNumber?
*Rule: constants where nothing is computed.* An expression is a constant there when its normal form is a number. These are known:
literals, their conversions, and the operators `+`, `-`, `*`, `<<`, `>>`, `&`, `|`, `^` and `~`, comparisons, and a choice by a
condition that is known. So are the calls of functions, methods and initializers with `@always_inline("builtin")`, which stand for
their bodies, and the fields of a struct made by one.

These are unknown: a parameter in brackets, the variable of a `comptime for`, the call of any other function, `Bool(x)`, the operators `//`, `%`
and `**` on two integers with a type, a conversion of a number that has another type, and an element of a list. A
constant with a name is what its declaration says, so one that a call gives is unknown too. What is unknown may cancel out:
```
def f() -> Int:
    return 3

def main():
    print(Int(mlir_value=__mlir_op.`index.constant`[value=(f() - f()).__mlir_index__()]()))
```
prints 0, and without `- f()` the value is no constant.
:::

```pins
MojoGrimoire.Comptime.Reduced 14571971207076543052

MojoGrimoire.Comptime.Reduced.placed 5773416409331635683

MojoGrimoire.Comptime.convertedKind? 18256504907186987691

MojoGrimoire.Comptime.reducedOperation 11537534311162812263

MojoGrimoire.Comptime.reduced 16923777856186320248

MojoGrimoire.Comptime.reducedNumber? 6441001622379847284
```
