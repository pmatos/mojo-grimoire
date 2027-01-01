import VersoManual
import MojoGrimoire.Interp.ForeignValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What crosses to C and back: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.heldNumbers MojoGrimoire.Interp.shownAddress
*Definition: the numbers in a value.* They are those of its parts, in order. A pointer is its
address, a function has an address too, a view is the address of what it shows and its length, and an optional pointer that holds nothing is 0. An optional number of a file
that holds nothing is -1. Any other `Optional`
that holds nothing has a flag that is 0, and nothing defines the bytes before it.
:::

:::readable MojoGrimoire.Interp.Number.size MojoGrimoire.Interp.registerNumber MojoGrimoire.Interp.registerOf MojoGrimoire.Interp.foreignNumbers
*Rule: what a C function gets.* A number or an address fills one register. Any other value fills
one for each eight of its bytes, the lowest byte first, so `(Int32(1), Int32(3))` is the word
`1 + 3 * 2**32`. The bytes between the parts of a value are not defined, and what a register
holds counts only up to the first such byte. A value that crosses in memory takes no
register, so `labs((1, 2, 3), -5)` gives 5.
:::

:::readable MojoGrimoire.Interp.resultRegisters MojoGrimoire.Interp.foreignValue MojoGrimoire.Interp.widerResult MojoGrimoire.Interp.foreignResult
*Rule: what a program gets.* A C function leaves its results in registers, words and
floating-point numbers apart. The program takes the bytes that its type has there. So it takes the
low bits of a result that is wider than the type it asks for, and for `Bool` the lowest bit. A pair
of `Int32` takes both halves of one word, and an array or a struct takes a number for each of its parts. An
`Optional` of a pointer holds nothing when the address is 0, one of the number of a file when that is -1, and any other
one when its flag is 0. An integer that has more bytes than the function gives misses the others: a program may take it and
leave it unused, but one that reads it is outside the subset. So is a program that takes such a byte
as a part of any other value.
:::

```pins
MojoGrimoire.Interp.heldNumbers 13401886225523111813

MojoGrimoire.Interp.Number.size 11558758109338431241

MojoGrimoire.Interp.registerNumber 371700475429128889

MojoGrimoire.Interp.registerOf 13056466347770479105

MojoGrimoire.Interp.foreignNumbers 3490524406646840373

MojoGrimoire.Interp.resultRegisters 15590622882504802589

MojoGrimoire.Interp.foreignValue 9533400705236606482

MojoGrimoire.Interp.foreignResult 5043517916778885992

MojoGrimoire.Interp.widerResult 1814155530931599994

MojoGrimoire.Interp.shownAddress 15400965222621789224
```
