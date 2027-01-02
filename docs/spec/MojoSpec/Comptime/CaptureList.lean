import VersoManual
import MojoGrimoire.Comptime.CaptureList
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Capture lists: readable blocks" =>

:::moduleDocs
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

:::readable MojoGrimoire.Comptime.registerType MojoGrimoire.Comptime.heldInRegisters
*Rule: closures held in registers.* A closure is held in registers when all that it captures is `RegisterPassable`: numbers, `Bool`, `StaticString`, plain functions, views, pointers, the structs that
declare it, a `Tuple`, an `Optional` or a `Variant` of such types, and closures held in registers. A parameter `T` is, when its bounds or a claim that is known
say so. What is captured by reference counts by the type of the variable and by the claims known where that is declared. Any other closure is held in memory.
The declaration as written tells it, once for each closure in its text and for all the instances.
:::

:::readable MojoGrimoire.Comptime.isPassedByValue
*Definition: parameters that are no place.* A `read` parameter of a type that is used
by value, such as `n: Int`, holds a copy and has no place in memory that a closure
could refer to. What a closure captures of it by `imm` is such a value too. The type
is the one that the function declares: a parameter of the type `T`, which stands for
`Int` in some call, is a place.
:::

:::readable MojoGrimoire.Comptime.isReferred MojoGrimoire.Comptime.holdHere MojoGrimoire.Comptime.copiedByCapture MojoGrimoire.Comptime.capture
*Rule: the words of a capture list.*

- `imm x` refers to `x`, which the body can only read.
- `mut x` refers to `x`, which the body can change. It is an error when `x`
  cannot be changed where the closure is made (`immutablePlace`).
- `ref x` is `mut x` when `x` can be changed there, and else `imm x`.
- Neither `mut x` nor `ref x` can name a parameter that is no place
  (`immutablePlace`).
- `var x` holds a copy, and is `implicitCopy` when the type cannot be copied
  implicitly, even at the last use of `x`. A `StringSpan` is copied too.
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
MojoGrimoire.Comptime.isTrivial 18104494724615992596

MojoGrimoire.Comptime.Way 15992694640892064206

MojoGrimoire.Comptime.Way.refers 17694200589496857102

MojoGrimoire.Comptime.Captured 3463229960819915700

MojoGrimoire.Comptime.isReferred 5640094084296407871

MojoGrimoire.Comptime.holdHere 12037524882428117892

MojoGrimoire.Comptime.capture 3098111270004102632

MojoGrimoire.Comptime.capturedBy 16058255036528185637

MojoGrimoire.Comptime.isPassedByValue 5368985702904060235

MojoGrimoire.Comptime.registerType 12818096084055063882

MojoGrimoire.Comptime.heldInRegisters 12088234932648948524

MojoGrimoire.Comptime.copiedByCapture 2233198901381483979
```
