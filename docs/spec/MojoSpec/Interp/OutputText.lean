import VersoManual
import MojoGrimoire.Interp.OutputText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What goes to the outputs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.changing
*Definition: an operation that only changes the surroundings.* It gives nothing else,
or an error.
:::

:::readable MojoGrimoire.Interp.putOutput MojoGrimoire.Interp.outputOf MojoGrimoire.Interp.numberOf MojoGrimoire.Interp.sendBytes MojoGrimoire.Interp.writeText
*Rule: writing to a descriptor.* What goes to the output of the program is printed, in order with
what `print` prints. What goes to the standard error output is kept
apart, and is lost at compile time. Which of the two a number stands for depends on what has the number at that moment. A text for a
file goes to its position. A number below 0 names no open file. A write to a number that names none, or a file that is only read,
is lost.
:::

:::readable MojoGrimoire.Interp.unfinishedBytes MojoGrimoire.Interp.putOutputBytes
*Rule: writing bytes to an output.* The bytes of a character may come one by one: those
at the end that begin a character wait for the next that go to the same output, from a
`print` too. Bytes that are no UTF-8 with those before them are outside the subset, and
so is a part of a character at compile time.
:::

```pins
MojoGrimoire.Interp.changing 7761689500286738548

MojoGrimoire.Interp.putOutput 15648035665355413143

MojoGrimoire.Interp.writeText 3059045333639168679

MojoGrimoire.Interp.unfinishedBytes 13239172340062692327

MojoGrimoire.Interp.putOutputBytes 1309417421763439281

MojoGrimoire.Interp.outputOf 2258448357663301985

MojoGrimoire.Interp.numberOf 1426275479655455098

MojoGrimoire.Interp.sendBytes 15664477806283724191
```
