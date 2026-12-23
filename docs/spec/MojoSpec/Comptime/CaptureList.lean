import VersoManual
import MojoGrimoire.Comptime.CaptureList
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Capture lists: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.madeImplicitly
*Rule: implicit copies.* A number, a `Bool`, a string, a function and a struct
that declares it can be copied where they are used by their bare name.
:::

:::readable MojoGrimoire.Comptime.isTrivial
*Rule: trivial closures.* A closure is trivial when each variable that it
captures is of a trivial type, by reference too, or when it captures none. Such a
closure is used by value, as an `Int` is, and `f^` does not end it.
:::

:::readable MojoGrimoire.Comptime.Way MojoGrimoire.Comptime.Way.refers MojoGrimoire.Comptime.Captured
*Definition: captures.* A closure refers to a variable, to read it or to change
it, or holds a value of its own, which is a copy or is moved out of the variable.
:::

:::readable MojoGrimoire.Comptime.isReferred MojoGrimoire.Comptime.holdHere MojoGrimoire.Comptime.capture
*Rule: the words of a capture list.*

- `imm x` refers to `x`, which the body can only read.
- `mut x` refers to `x`, which the body can change. It is an error when `x`
  cannot be changed where the closure is made (`immutablePlace`).
- `ref x` is `mut x` when `x` can be changed there, and else `imm x`.
- `var x` holds a copy, and is `implicitCopy` when the type cannot be copied
  implicitly, even at the last use of `x`.
- `var x^` holds the value of `x`, which has none after it. It is an error when
  `x` can only be read there (`transferFromBorrowed`), or when `x` is a reference
  to a variable, such as one that the function around captured by `mut`
  (`transferFromElement`).

What the list names must be a variable that the function around the closure
declares or captures. A name that nothing declares is `unknownVariable`, and one
that the function around does not capture is `notCaptured`. A function, a type or
an expression in the list is `invalidCapture`, and so is `^` without `var`.
:::

:::readable MojoGrimoire.Comptime.capturedBy
*Rule: the default.* A word without a name captures, in that way, each variable
that the body uses and the list does not name. The fields of the closure are those
that the list names, in its order, used or not, and then those of the default, in
the order of their first use. A second default is `duplicate`, and so is a second
entry for one variable.
:::

```pins

MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.isTrivial 18104494724615992596

MojoGrimoire.Comptime.Way 15992694640892064206

MojoGrimoire.Comptime.Way.refers 17694200589496857102

MojoGrimoire.Comptime.Captured 3463229960819915700

MojoGrimoire.Comptime.isReferred 5640094084296407871

MojoGrimoire.Comptime.holdHere 12037524882428117892

MojoGrimoire.Comptime.capture 4277377919358102176

MojoGrimoire.Comptime.capturedBy 16058255036528185637
```
