import VersoManual
import MojoGrimoire.Interp.ForeignOutput
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions that write: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.emitBytes MojoGrimoire.Interp.flushOutput MojoGrimoire.Interp.bufferOutput
*Rule: two ways to the output.* What `print` and `write` write comes out at once.
What `puts`, `putchar` and `printf` write waits in a buffer of C. It comes out when
the buffer is full, when the program calls `fflush`, and when the program ends. It goes to what has the number 1
at that moment. If that cannot be written to, the text is lost, and `fflush` gives -1.
So a line of `print` can come before a line that `puts` wrote earlier.
:::

:::readable MojoGrimoire.Interp.formatted MojoGrimoire.Interp.formatted.count MojoGrimoire.Interp.formatted.directive
*Rule: writing by a format.* The directives take the arguments one after the
other. An argument that does not fit its directive, or is missing, is not
defined, so it is outside the subset. The address 0 is written as `(null)` by
`%s`.

A `Float64` reaches such a function only when the call says how many arguments
come before those of the format, with `num_fixed_args`. Without that it is
outside the subset.
:::

:::readable MojoGrimoire.Interp.scanText
*Rule: reading by a format.* `sscanf` reads numbers, words and characters of a
text, and stores them at the addresses that it gets. It stops at the first that
does not fit, and gives how many it stored. A text that ends before the first
one gives -1.
:::

:::readable MojoGrimoire.Interp.formatFunctions MojoGrimoire.Interp.runFormat
*Definition: the functions.* `printf` writes to the standard output, `dprintf` to a
descriptor, `sprintf` to memory, and `snprintf` to memory with room for a
number of bytes, the zero byte included. All give the length of the whole text.
:::

```pins
MojoGrimoire.Interp.emitBytes 12049319561864792644

MojoGrimoire.Interp.flushOutput 6649295649740910951

MojoGrimoire.Interp.bufferOutput 11022700944180518789

MojoGrimoire.Interp.formatted 17032407960944221125

MojoGrimoire.Interp.formatted.count 13145304636451419763

MojoGrimoire.Interp.formatted.directive 2186865801216128059

MojoGrimoire.Interp.scanText 999668509364015294

MojoGrimoire.Interp.formatFunctions 13863893211110457075

MojoGrimoire.Interp.runFormat 13407716072372262923
```
