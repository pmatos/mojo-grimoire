import VersoManual
import MojoGrimoire.Interp.Writers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Sink MojoGrimoire.Interp.bufferName MojoGrimoire.Interp.Sink.start
*Definition: the writers of the library.* A text is written to a `String`, to the
line that `print` writes, or to a counter. The last two are one kind here, since
they are given each value once and no program can name them.
:::

:::readable MojoGrimoire.Interp.writerCall MojoGrimoire.Interp.pieceCall MojoGrimoire.Interp.putPieces MojoGrimoire.Interp.Value.pieces MojoGrimoire.Interp.writeValue
*Rule: writing a value.* A struct writes itself with its own `write_to`, or as
`Writable`'s default does, `self` borrowed. So a `print` inside `write_to` comes
out before the line that holds the struct's text. A list or an array writes `[`,
its elements with `, ` between them, and `]`. Any other value gives the pieces of
its text in order. A `String` appends each piece. A writer that the program
declares runs its `write_string` once for each. Writing borrows a value and
copies nothing.
:::

:::readable MojoGrimoire.Interp.writtenText MojoGrimoire.Interp.writeValues
*Rule: how often a value is written.* `print` writes each value once. `w.write(a,
b)` writes the values in order, and if $`w` is a `String` it first writes them
all to a counter. One value alone is written once, unless the function takes
$`w` as a writer of any type, where it is counted too. The writes within a
`write_to` follow the same rule for the writer that it is given, so with
`w.write(self.a)` in the `write_to` of $`x`, `String(x)` writes `x.a` once while
it counts and twice for the text.
:::

```pins
MojoGrimoire.Interp.Sink 4047355494102852837

MojoGrimoire.Interp.bufferName 9212070315971252476

MojoGrimoire.Interp.Sink.start 4959749948450073438

MojoGrimoire.Interp.writerCall 8401996705318264442

MojoGrimoire.Interp.pieceCall 4448523279057744836

MojoGrimoire.Interp.putPieces 910200542531318432

MojoGrimoire.Interp.Value.pieces 11550763691400938117

MojoGrimoire.Interp.writeValue 16081747272627352209

MojoGrimoire.Interp.writtenText 5416819377100971083

MojoGrimoire.Interp.writeValues 4706023505058214095
```
