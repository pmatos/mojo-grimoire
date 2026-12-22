import VersoManual
import MojoGrimoire.Check.ByteLength
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.ByteLength` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The bytes of a list's elements: readable blocks" =>

:::moduleDocs
:::

A call `xs.byte_length()` of a list gives the number of bytes that its
elements occupy: the length of the list times the size of its element
type, as an `Int`. Spare capacity does not count, and neither does storage
that an element owns elsewhere, such as the elements of a nested list.

:::readable MojoGrimoire.Check.typeLayout MojoGrimoire.Check.structLayouts
*Definition: the layout of a type.* An `Int`, a `Bool`, a `String` and a list have the
layouts of the byte layout rules, whatever the elements of the list. A
thin function value has the size and alignment of an `Int`.
A 64-bit integer is laid out as an `Int`, and an 8-bit integer or a boolean
scalar as a `Bool`. A `Float64` is laid out as an `Int` and a floating-point
type of 8 bits as a `Bool`. The layouts of the other widths and of the
special formats are not specified yet. An
array repeats the layout of its element type, and a struct lays out its
fields in declaration order, so that a struct may be declared after one
that holds it. `None`, a quoted literal, a type that is not known, and a struct
that holds itself or such a type by value have no layout.

For example, a list of one struct with a `Bool` and an `Int` occupies 16
bytes, and a list of three `Bool`s occupies three. A list of three
Strings occupies 72 bytes even if every String in it is empty.
:::

:::readable MojoGrimoire.Check.byteLengthName MojoGrimoire.Check.byteLengthSize MojoGrimoire.Check.sizedMethodName
*Definition: the size that a call carries.* The result of `byte_length`
depends on the element type, which a list value does not hold. So a call
of `byte_length` on a list is named with the size $`k` of its element
type, `byte_length$`$`k`, and the size is read back from the name. Any
other method, and a receiver that is no list, keeps its name.
:::

```pins
MojoGrimoire.Check.typeLayout 12097447448910893119

MojoGrimoire.Check.structLayouts 14692270330354838760

MojoGrimoire.Check.byteLengthName 7515720462677551510

MojoGrimoire.Check.byteLengthSize 6935530843184808449

MojoGrimoire.Check.sizedMethodName 18358021515397903631
```
