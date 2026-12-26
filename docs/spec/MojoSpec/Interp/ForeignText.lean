import VersoManual
import MojoGrimoire.Interp.ForeignText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions on texts: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.bytesOf MojoGrimoire.Interp.putBytes MojoGrimoire.Interp.textFunctions MojoGrimoire.Interp.elementAt MojoGrimoire.Interp.runOnText MojoGrimoire.Interp.runOnText.moveBytes
*Definition: the functions on texts and bytes.*

- `strlen` and `strnlen` give the length of a text.
- `strcmp`, `strcoll`, `strncmp`, `memcmp` and `bcmp` compare, and read no byte after the
  first that differs. `strcasecmp` and
  `strncasecmp` take capital letters of ASCII for small ones.
- `strchr`, `strrchr`, `strstr`, `strpbrk`, `memchr` and `memmem` give the address
  of what they find, or 0. `strspn` and `strcspn` count the bytes at the start
  that are in a set, or are not.
- `strcpy`, `stpcpy`, `strncpy`, `strcat` and `strncat` copy a text, and `memcpy`
  and `memmove` bytes. `memset` and `bzero` write one byte again and again.

`memcpy` and `memmove` copy whole values where both sides hold values of one
type, so a program can copy numbers, pointers and structs with them. A copy
between two ranges that overlap is not defined, except by `memmove`, so it is
outside the subset.
:::

:::readable MojoGrimoire.Interp.takeWord
*Rule: words of a text.* `strtok` gives the next word of a text, and puts a zero
byte after it. The library remembers where the word ended. A call with the
address 0 goes on there.
:::

:::readable MojoGrimoire.Interp.numberFunctions MojoGrimoire.Interp.readNumber
*Definition: numbers from texts.* `strtol`, `strtoul`, `strtod` and their like read
a number at the start of a text. They store where it ends, unless the address for
that is 0, and note an error when it is out of range. `atoi`, `atol` and `atof` do
the same, and store nothing. `atoi` gives the low 32 bits of the number.
:::

```pins
MojoGrimoire.Interp.bytesOf 5155343845744177720

MojoGrimoire.Interp.putBytes 16109801703519794270

MojoGrimoire.Interp.textFunctions 3570763923377525172

MojoGrimoire.Interp.elementAt 12196160058419810303

MojoGrimoire.Interp.runOnText 8550058262209586682

MojoGrimoire.Interp.runOnText.moveBytes 14839453678055573153

MojoGrimoire.Interp.takeWord 17914810712618888596

MojoGrimoire.Interp.numberFunctions 15619521224944715440

MojoGrimoire.Interp.readNumber 8036932220236524389
```
