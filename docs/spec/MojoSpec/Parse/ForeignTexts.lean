import VersoManual
import MojoGrimoire.Parse.ForeignTexts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Uses of texts for C: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.writtenForeign MojoGrimoire.Parse.shownTy MojoGrimoire.Parse.heldForeign MojoGrimoire.Parse.shownForeign MojoGrimoire.Parse.foreignTextCall
*Rule: a text for C as text.* `String(p)` and `print(p)` take the bytes of a text for
C, and `len(p)` counts them. `print` keeps the owner of the bytes alive until they
are written. The arguments of any other call are not looked at here.
:::

:::readable MojoGrimoire.Parse.pointerRepr
*Rule: the text of a pointer.* The text of any other pointer is its address, in `print` and `String`: `0x` and
the hexadecimal digits. `repr(p)` also names the type. For a pointer to an `Int` that may change, it is
`Pointer[mut=True, SIMD[DType.int, 1], address_space=AddressSpace.generic](0x10)`.
:::

:::readable MojoGrimoire.Parse.foreignComparison
*Rule: comparison.* Two texts for C are equal when their bytes are. A text for C
does not compare with a `String` (`noMatchingMethod`), and has no order
(`missingMethod`).
:::

:::readable MojoGrimoire.Parse.formattedForeign
*Rule: writing by a format.* A field that asks for the `repr` of a text for C gets it as one
more value, which is written as it is. A format that is no literal is outside the subset when a
text for C is among its values.
:::

:::readable MojoGrimoire.Parse.foreignBytes MojoGrimoire.Parse.foreignMethod MojoGrimoire.Parse.foreignTextMade
*Rule: making and using texts for C.* `as_c_string_span` makes one of a literal, of a
`StaticString` and of a `String`, which must be a place that can change. `CStringSpan(unsafe_from_ptr=p)` makes one of a
pointer to characters of C, and of nothing else (`noMatchingInit`). A view of a part of a
`String` makes none, since no zero byte ends it (`typeMismatch`). `p.ptr()` gives the
pointer back, which can only read, and `p.as_bytes()` gives a view of the bytes.
`unsafe_ptr()` of a `StaticString` gives a pointer to its first byte. A string literal has no
such method (`unknownAttribute`).
:::

```pins
MojoGrimoire.Parse.writtenForeign 2204553236992907529

MojoGrimoire.Parse.shownTy 10963860682974376207

MojoGrimoire.Parse.heldForeign 520674205202703545

MojoGrimoire.Parse.shownForeign 3011089601273117692

MojoGrimoire.Parse.foreignTextCall 9894900183309850385

MojoGrimoire.Parse.foreignComparison 4547882843886811055

MojoGrimoire.Parse.foreignBytes 7085210405927952230

MojoGrimoire.Parse.foreignMethod 6823345646840884787

MojoGrimoire.Parse.foreignTextMade 919633860557531573

MojoGrimoire.Parse.pointerRepr 2702646013827372289

MojoGrimoire.Parse.formattedForeign 5026355691202351059
```
