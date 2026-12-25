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

:::readable MojoGrimoire.Interp.openWriter MojoGrimoire.Interp.closeWriter
*Definition: a `String` that is none for a while.* What is written to a `String`
between these two is given to it once, as a line of `print` would be. They
nest: the last one that closes makes it a `String` again.
:::

:::readable MojoGrimoire.Interp.writerCall MojoGrimoire.Interp.pieceCall MojoGrimoire.Interp.putPieces MojoGrimoire.Interp.Value.pieces MojoGrimoire.Interp.writeValue
*Rule: writing a value.* A struct writes itself with its own `write_to`, or as
`Writable`'s default does, `self` borrowed. So a `print` inside `write_to` comes
out before the line that holds the struct's text. A list or an array writes `[`,
its elements with `, ` between them, and `]`, and for these a `String` is none. A pointer in a list or a struct writes its address. Any other value gives the pieces of
its text in order. A `String` appends each piece. A writer that the program
declares runs its `write_string` once for each. Writing borrows a value and
copies nothing.
:::

:::readable MojoGrimoire.Interp.Value.reprPieces
*Definition: the pieces of a representation.* A number gives the name of its
type, `(`, its own pieces and `)`. A text gives a piece for each character that
stands for itself or as an escape, as its definition says.
:::

:::readable MojoGrimoire.Interp.collected MojoGrimoire.Interp.writtenText MojoGrimoire.Interp.heldBytes MojoGrimoire.Interp.countedLong MojoGrimoire.Interp.writeValues
*Rule: how often a value is written.* `print` writes each value once. `w.write(a,
b)` writes the values in order, and if $`w` is a `String` it first writes them
all to a counter. One value alone is written once, unless the function takes
$`w` as a writer of any type, where it is counted too.

The writes within a `write_to` follow the same rule for the writer that it is
given. A `String` holds up to 23 bytes in itself. If it has no more than these
with what was counted, the values are then written to the `String`. So with
`w.write(self.a)` in the `write_to` of $`x`, `String(x)` of a short text writes
`x.a` once while it counts and twice for the text. If it gets longer, they are
written to it as to a writer that is no `String`, and `x.a` once more only.
:::

```pins
MojoGrimoire.Interp.Sink 4047355494102852837

MojoGrimoire.Interp.bufferName 9212070315971252476

MojoGrimoire.Interp.Sink.start 4503558691952430443

MojoGrimoire.Interp.writerCall 8401996705318264442

MojoGrimoire.Interp.pieceCall 4448523279057744836

MojoGrimoire.Interp.putPieces 2115796294921714433

MojoGrimoire.Interp.Value.pieces 11550763691400938117

MojoGrimoire.Interp.writeValue 1379678991961883810

MojoGrimoire.Interp.writtenText 2333011069551058161

MojoGrimoire.Interp.writeValues 12675205416043417589

MojoGrimoire.Interp.openWriter 15091468971069423889

MojoGrimoire.Interp.closeWriter 11633153125269545573

MojoGrimoire.Interp.Value.reprPieces 4121318123437046972

MojoGrimoire.Interp.collected 15652742148209452010

MojoGrimoire.Interp.heldBytes 11958115883115061751

MojoGrimoire.Interp.countedLong 3167904891994171040
```
