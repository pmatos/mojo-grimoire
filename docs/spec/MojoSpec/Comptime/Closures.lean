import VersoManual
import MojoGrimoire.Comptime.Closures
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions inside functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.nextNumber MojoGrimoire.Comptime.innerNames
*Rule: the names in the body.* A function inside another sees the names of the
file and the constants and the types around it. Of the variables around it, a
closure sees those that it captures, and a plain function none: to use any other
one is `notCaptured`. So is a call of itself.
:::

:::readable MojoGrimoire.Comptime.asFree MojoGrimoire.Comptime.addHeadCopy MojoGrimoire.Comptime.inOrder MojoGrimoire.Comptime.checkedParams MojoGrimoire.Comptime.addHead
*Rule: where it is checked.* The body is checked where the `def` stands, called or
not, after the statements before it and before those after it. A function inside
another may have parameters in brackets, a `where` and decorators, as any function has. An argument with the name of a parameter in brackets is `duplicate`.
:::

:::readable MojoGrimoire.Comptime.lambdaBody
*Rule: the result of a `lambda`.* `lambda (a: Int) -> Int: e` gives the value of
`e`. Without `->` the result has the type of `e`, and there is none when `e` has
none. A type that names a parameter in brackets of the `lambda` has to be written. `x = e` may stand there instead of an expression.
:::

:::readable MojoGrimoire.Comptime.declarePlain
*Rule: plain functions.* A `def` without a capture list, or with `{}`, is an
ordinary function that only the rest of its block can name. It can be overloaded
by another one of the block, and used as a value of its `thin` type.
:::

:::readable MojoGrimoire.Comptime.closureInit MojoGrimoire.Comptime.declareClosure
*Definition: closures.* A `def` with a capture list makes a value: a struct whose
fields are its captures, and whose call runs the body. In the body a field
is a part of the closure, and what the closure refers to is a parameter. A pointer among
its captures has an origin parameter in its type for each of its origins, the same one for two pointers with one origin: a closure that refers to
`var parts = s.split(" ")` need not capture `s`. It can be
copied implicitly when each field can. When each field is `Copyable` so is the
closure, but only a function that takes it with that bound can copy it: the
closure itself has no method `copy`. Its copies refer to the same variables.
A closure is made in these steps:

- what `var x` captures is passed as to a `var` parameter: `x` itself at its last
  use, and else a copy;
- each field is made, in order, by a copy of what was passed, or by a move for
  `var x^`;
- what was passed dies, the last one first.
:::

:::readable MojoGrimoire.Core.Param.isCalledClosure
*Rule: a body that changes what the closure holds.* The body may change a variable that it captures by `var` as it may change one of its own. The variable outside
does not change. A closure in memory keeps the change, so the next call sees it, and a copy of the closure has the value of the moment and is apart
from then on. Each call of a closure in registers works on a copy of the closure, so it starts from what was captured: with `n` of `1`,
three calls of `def step() {var n} -> Int: n += 1; return n` give `2` each. At compile time every change lasts. A call reads the closure, so two arguments of one call
may be the same closure. A variable that the body moves away and does not fill again is `uninitializedAtExit`.
:::

:::readable MojoGrimoire.Comptime.usesFor MojoGrimoire.Comptime.declareUnused
*Rule: a closure that nothing uses.* It is made all the same, and dies before what
was passed for its copies.
:::

:::readable MojoGrimoire.Comptime.loopOf MojoGrimoire.Comptime.Read MojoGrimoire.Comptime.makeClosure
*Rule: a `def` in a block.* The closure is made each time that the `def` is
reached, and stands in a variable with the name of the `def`, which no other name
of the block may have. Each variable that it captures needs a value there. The
variable of a loop over a range counts the rounds by itself: a closure that
captures it by `mut` changes a copy of the round.
:::

```pins
MojoGrimoire.Comptime.nextNumber 5329281158763101455

MojoGrimoire.Comptime.innerNames 8949165645728300569

MojoGrimoire.Comptime.asFree 15031578099385284852

MojoGrimoire.Comptime.inOrder 2508294757836991966

MojoGrimoire.Comptime.checkedParams 8336624959164994808

MojoGrimoire.Comptime.addHead 15077201295524241430

MojoGrimoire.Comptime.lambdaBody 6968025395030889677

MojoGrimoire.Comptime.declarePlain 3668244311925701523

MojoGrimoire.Comptime.closureInit 18195121895709906784

MojoGrimoire.Comptime.declareClosure 17339934933750426962

MojoGrimoire.Comptime.usesFor 12580651421088989288

MojoGrimoire.Comptime.declareUnused 4621704441663871191

MojoGrimoire.Comptime.loopOf 10270253286626401182

MojoGrimoire.Comptime.Read 8005683075298439364

MojoGrimoire.Comptime.makeClosure 17122813771366737706

MojoGrimoire.Comptime.addHeadCopy 11020945643561741198

MojoGrimoire.Core.Param.isCalledClosure 245156347315887672
```
