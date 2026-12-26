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
line that `print` writes, or to a counter. No program can name the last two, and
both are given each value once.
:::

:::readable MojoGrimoire.Interp.changing MojoGrimoire.Interp.writeText
*Rule: writing.* What is written to the standard output is printed, in order with
what `print` prints. What is written to the standard error output is kept
apart, and is lost at compile time. What a program writes to a file that it opened only to read is lost, and
nothing is raised.
:::

:::readable MojoGrimoire.Interp.lineName MojoGrimoire.Interp.lineBytes MojoGrimoire.Interp.lineWriter MojoGrimoire.Interp.linePiece MojoGrimoire.Interp.writeLine
*Rule: the line of a `print`.* The line holds up to 4096 bytes of text. A piece that
has no room beside what the line holds sends that to the output first, and a piece
longer than 4096 bytes then goes there at once. What the line holds
at the end is sent last.

So what a `print` inside the `write_to` of $`x` writes comes out before the line of
`print(x)`, unless that is long. Let the body be `w.write(a)`, `print(1)`,
`w.write(b)`, `print(2)`, where `a` and `b` have 3000 bytes each. The line holds `a`
when `1` comes out, and sends it to make room for `b`. The output is `1`, then `a`
and `2` on one line, then `b`.

A `write` on an output, such as `o.write(x)` with `var o = stdout`, has no such line:
each piece goes to the output as it is written, before a `print` that comes after it
in the `write_to`.
:::

:::readable MojoGrimoire.Interp.openWriter MojoGrimoire.Interp.closeWriter
*Definition: a `String` that is none for a while.* What is written to a `String`
between these two is given to it once, as a line of `print` would be. They
nest: the last one that closes makes it a `String` again.
:::

:::readable MojoGrimoire.Interp.writerCall MojoGrimoire.Interp.pieceCall MojoGrimoire.Interp.putPieces MojoGrimoire.Interp.Value.pieces MojoGrimoire.Interp.writeValue
*Rule: writing a value.* A struct writes itself with its own `write_to`, or as
`Writable`'s default does, `self` borrowed. A list or an array writes `[`,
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
MojoGrimoire.Interp.changing 7761689500286738548

MojoGrimoire.Interp.writeText 10929985735030661056

MojoGrimoire.Interp.Sink 4047355494102852837

MojoGrimoire.Interp.bufferName 9212070315971252476

MojoGrimoire.Interp.Sink.start 4503558691952430443

MojoGrimoire.Interp.writerCall 8401996705318264442

MojoGrimoire.Interp.pieceCall 4448523279057744836

MojoGrimoire.Interp.putPieces 17560356923822159451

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

MojoGrimoire.Interp.lineName 9446741444948096335

MojoGrimoire.Interp.lineBytes 4284506753285515914

MojoGrimoire.Interp.lineWriter 8536391445606060440

MojoGrimoire.Interp.linePiece 7047358506403309485

MojoGrimoire.Interp.writeLine 12631276950606195395
```
