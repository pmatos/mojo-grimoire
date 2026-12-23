import VersoManual
import MojoGrimoire.Interp.Foreign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What C functions do: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.foreignNumbers MojoGrimoire.Interp.foreignInt
*Definition: what a C function gets.* A C function gets the numbers that its
arguments hold, one after the other. It takes the low bits of a number that is
wider than what it declares. A narrower number has upper bits that nothing
defines, so such a call is outside the subset.
:::

:::readable MojoGrimoire.Interp.foreignResult
*Definition: what a program gets.* A program takes the low bits of a result
that is wider than the type it asks for, and for `Bool` the lowest bit. A
struct or a tuple takes one result for each number in it.
:::

:::readable MojoGrimoire.Interp.magnitude MojoGrimoire.Interp.shiftLetter MojoGrimoire.Interp.onDescriptor
*Definition: the parts of the C functions.* The magnitude of the lowest number
of a type is that number itself, since the type has no other. The letters that
change case are those of ASCII, and every other byte stays as it is. A function
on an open file gives -1 when it fails. What a program does with its standard
output through C is outside the subset.
:::

:::readable MojoGrimoire.Interp.runForeign
*Definition: the C functions.*

- `abs`, `labs` and `llabs` give the magnitude of a number.
- `toupper` and `tolower` change the case of a letter.
- `ldiv` and `lldiv` give a quotient, rounded towards zero, and its remainder.
  A division by zero is outside the subset.
- `srand` and `usleep` do nothing that a program can see.
- `close` closes an open file, and `lseek` moves its position from the start,
  from where it is, or from the end, and gives the new one.

Any other C function is outside the subset, and so is a call with fewer
arguments than the function takes. Further arguments change nothing.
:::

:::readable MojoGrimoire.Interp.foreignDepth MojoGrimoire.Interp.callForeign
*Rule: calling a C function.* A call reads its arguments, runs the function on
their numbers and makes a value of the type of the result. An argument that is
an address is outside the subset. No C function runs at compile time: the call
fails.
:::

```pins
MojoGrimoire.Interp.foreignNumbers 16560233879120234634

MojoGrimoire.Interp.foreignInt 7843030707880239408

MojoGrimoire.Interp.foreignResult 15732470445844965419

MojoGrimoire.Interp.magnitude 14236393748386860018

MojoGrimoire.Interp.shiftLetter 8100414792517775458

MojoGrimoire.Interp.onDescriptor 12260010679264173243

MojoGrimoire.Interp.runForeign 5956658436723696320

MojoGrimoire.Interp.foreignDepth 14262368236175305799

MojoGrimoire.Interp.callForeign 3819515968432220923
```
