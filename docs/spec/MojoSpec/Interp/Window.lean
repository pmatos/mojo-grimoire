import VersoManual
import MojoGrimoire.Interp.Window
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bytes at another type" =>

:::moduleDocs
:::

Memory holds bytes, and the type of a pointer says what they mean. A program
may read an `Int` as eight values of type `UInt8`, or two values of type
`UInt32` as one `UInt64`.

:::readable MojoGrimoire.Core.Number.bits MojoGrimoire.Core.Number.ofBits
*Definition: a number as bits.* Each number is a pattern of as many bits as its
type has: a signed integer in two's complement, and a floating-point number in
its own format. Each pattern is one number of the type. `True` is the byte 1
and `False` the byte 0.
:::

:::readable MojoGrimoire.Interp.bytesAt MojoGrimoire.Interp.withBytes MojoGrimoire.Interp.numberType
*Definition: the bytes of a number.* The byte $`i` of a number is
$`\lfloor b / 256^i \rfloor \bmod 256` for its bits $`b`, so the lowest byte comes first.
In memory, the `Int` 258 is the bytes 2, 1 and six zeros.
:::

:::readable MojoGrimoire.Interp.WindowPiece MojoGrimoire.Interp.WindowPart MojoGrimoire.Interp.Window
*Definition: a window.* A window shows some bytes of a value as a value of
another type. It lists the numbers that the bytes belong to, each with the
part of its bytes that the window shows. It also lists the numbers of the new
type, and the structs, arrays and optional values that they make. The bytes between two fields of a
struct belong to no number.
:::

:::readable MojoGrimoire.Interp.cutParts MojoGrimoire.Interp.partsAt MojoGrimoire.Interp.Window.piecesAt
*Definition: a part of a window.* A field or an element of the value that a window shows is made of those bytes of the
window that lie in it.
:::

```pins
MojoGrimoire.Core.Number.bits 1782664826991315152

MojoGrimoire.Core.Number.ofBits 8034689865308724738

MojoGrimoire.Interp.bytesAt 16927360851325263009

MojoGrimoire.Interp.withBytes 11314335782940379737

MojoGrimoire.Interp.numberType 5345688343045278631

MojoGrimoire.Interp.WindowPiece 4398948736827540711

MojoGrimoire.Interp.WindowPart 11003770089229897718

MojoGrimoire.Interp.Window 16901915153636801705
MojoGrimoire.Interp.cutParts 17353313698467927075

MojoGrimoire.Interp.partsAt 7158476855170467271

MojoGrimoire.Interp.Window.piecesAt 5033889460124325892

```
