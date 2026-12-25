import VersoManual
import MojoGrimoire.Core.Layout
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Byte layout: readable blocks" =>

:::moduleDocs
:::

On the 64-bit reference target, the layout of a value determines how
much space it occupies as an array element or a field of a struct.

:::readable MojoGrimoire.Core.Alignment MojoGrimoire.Core.Alignment.bytes MojoGrimoire.Core.Alignment.byte MojoGrimoire.Core.Alignment.word MojoGrimoire.Core.Alignment.bytes_pos MojoGrimoire.Core.Alignment.roundUp MojoGrimoire.Core.Alignment.roundUp_least
*Definition: alignment.* The alignment of a type is a power of two. A
value of the type starts at an address that is a multiple of it. A byte may
start at any address, and a word at a multiple of eight bytes. Rounding an
offset up gives the least aligned offset at or beyond it.
:::

:::readable MojoGrimoire.Core.Alignment.sup MojoGrimoire.Core.Alignment.bytes_sup MojoGrimoire.Core.Alignment.of_sup
*Definition: the greater alignment.* Of two alignments, one is a multiple of
the other. So an offset aligned for the greater one is aligned for both.
:::

:::readable MojoGrimoire.Core.Layout MojoGrimoire.Core.Layout.number MojoGrimoire.Core.Layout.int MojoGrimoire.Core.Layout.bool MojoGrimoire.Core.Layout.pointer MojoGrimoire.Core.Layout.view MojoGrimoire.Core.Layout.string MojoGrimoire.Core.Layout.list MojoGrimoire.Core.Layout.table MojoGrimoire.Core.Layout.error
*Definition: size and alignment.* The size of a value is the distance
in bytes between successive elements of its type in an array. This
distance is a multiple of the alignment. A number is aligned to its own
size: a `Bool` takes one byte, a `UInt16` two and an `Int` eight. A pointer
takes eight bytes. A view, such as a `Span`, takes 16: where its elements
start, and how many they are. A `String` and a list each take 24 bytes,
whatever the length of the text or the list, whose elements are stored
separately. A `Dict` and a `Set` take 64 bytes, and an `Error` takes 40. All of
these have word alignment.
:::

:::readable MojoGrimoire.Core.Layout.array MojoGrimoire.Core.Layout.array_element
*Rule: arrays.* An array of $`n` elements occupies $`n` times the size of
one element. Each element starts at an aligned offset and fits within
the array. Even an empty array has the alignment of its element type.
For example, `Array[Int, 0]` occupies zero bytes and has word alignment.
:::

:::readable MojoGrimoire.Core.Layout.vector
*Rule: vectors.* A vector takes the bytes of its lanes, like an array of them, but it lies at a
multiple of its own size. `SIMD[DType.uint32, 4]` takes 16 bytes and has an alignment of 16, where
an `Array[UInt32, 4]` has one of four. So a tuple of a `UInt8` and a `SIMD[DType.uint64, 4]` takes 64 bytes.
:::

:::readable MojoGrimoire.Core.Layout.fieldAlignment MojoGrimoire.Core.Layout.fieldAlignment_cons MojoGrimoire.Core.Layout.endOf MojoGrimoire.Core.Layout.endOf_append MojoGrimoire.Core.Layout.le_endOf MojoGrimoire.Core.Layout.fieldOffset MojoGrimoire.Core.Layout.disjoint
*Rule: fields.* A struct takes the greatest alignment of its fields,
or byte alignment if it has none. Place the fields in declaration order,
starting at offset zero. Round the current offset up to the field's
alignment, then advance by its size. Each field starts at or after the
end of every earlier field.

For example, an `Int` followed by two `Bool` fields puts the bytes at
offsets eight and nine. A `Bool`, an `Int` and a `Bool`, in that order,
start at offsets zero, eight and sixteen.
:::

:::readable MojoGrimoire.Core.Layout.raised
*Definition: a raised alignment.* A layout that is given another alignment has
the greater of the two, and a size that is padded to it.
:::

:::readable MojoGrimoire.Core.Layout.aggregate MojoGrimoire.Core.Layout.field_fits MojoGrimoire.Core.Layout.aggregate_least MojoGrimoire.Core.Layout.aligned_for_field MojoGrimoire.Core.Layout.array_field_aligned
*Rule: struct size.* Round the final offset up to the struct's
alignment. This gives the least aligned size that holds all the fields.
The two examples above take 16 and 24 bytes respectively. An empty
struct takes zero bytes.

Padding at the end of a struct belongs to that struct even when it is a
field of another. In an array of structs, every occurrence of each
field starts at an aligned offset.
:::

:::readable MojoGrimoire.Core.Layout.optional MojoGrimoire.Core.Layout.optional_fits
*Rule: optional values.* An `Optional` holds its value first, at offset
zero, and then a flag of one byte that says whether there is one. So an
`Optional[UInt32]` takes eight bytes and an `Optional[Int]` 16. Some types
never use all patterns of their bytes, such as a list, whose elements are
never at address zero. An `Optional` of such a type has no flag and takes no
more room than its value.
:::

:::readable MojoGrimoire.Core.Layout.variant
*Rule: values of one of several types.* A `Variant` holds its value at offset zero, in room for the
largest of its types at the greatest alignment of any. One byte after that room says which type the value
has. `Variant[Int, String]` takes 32 bytes and `Variant[UInt8, Bool]` two.
:::

:::readable MojoGrimoire.Core.Layout.occupiedBytes MojoGrimoire.Core.Layout.occupiedBytes_eq (pin := MojoGrimoire.Core.wrap)
*Definition: bytes occupied by list elements.* Multiply the length by
the size of one element and express the product as a signed 64-bit
`Int`, wrapping on overflow. When the product fits, it equals the size
of an array with the same elements. This count excludes the list header
and unused capacity. Three `Int` elements occupy 24 bytes. Three lists
as elements occupy 72 bytes, whatever their lengths.
:::

```pins
MojoGrimoire.Core.Layout.raised 2108705533621743517

MojoGrimoire.Core.Alignment 13656372500358039369

MojoGrimoire.Core.Alignment.bytes 10713748401165681794

MojoGrimoire.Core.Alignment.byte 7048485379355178469

MojoGrimoire.Core.Alignment.word 13809051144835920925

MojoGrimoire.Core.Alignment.bytes_pos 13137295318156598305

MojoGrimoire.Core.Alignment.roundUp 13573044827335238596

MojoGrimoire.Core.Alignment.roundUp_least 16637455361430895959

MojoGrimoire.Core.Alignment.sup 1958932003682232965

MojoGrimoire.Core.Alignment.bytes_sup 14693248801052530530

MojoGrimoire.Core.Alignment.of_sup 8625675236331325887

MojoGrimoire.Core.Layout 286666776134137056

MojoGrimoire.Core.Layout.number 6258369670384843591

MojoGrimoire.Core.Layout.int 11836952894061597938

MojoGrimoire.Core.Layout.bool 13199423596447332035

MojoGrimoire.Core.Layout.pointer 4218788117073830620

MojoGrimoire.Core.Layout.view 1309445486149474447

MojoGrimoire.Core.Layout.string 9788719249162271965

MojoGrimoire.Core.Layout.list 4445896541673980331

MojoGrimoire.Core.Layout.array 1979314356889574292

MojoGrimoire.Core.Layout.array_element 12905015115869259969

MojoGrimoire.Core.Layout.fieldAlignment 14637794242414741136

MojoGrimoire.Core.Layout.fieldAlignment_cons 8016783383309552149

MojoGrimoire.Core.Layout.endOf 5703924163263099051

MojoGrimoire.Core.Layout.endOf_append 14218145420718830371

MojoGrimoire.Core.Layout.le_endOf 2672381073072670367

MojoGrimoire.Core.Layout.fieldOffset 14583056257149811630

MojoGrimoire.Core.Layout.disjoint 13637425989228863466

MojoGrimoire.Core.Layout.aggregate 15300996281581061332

MojoGrimoire.Core.Layout.field_fits 2054085474475852798

MojoGrimoire.Core.Layout.aggregate_least 17042283085689976923

MojoGrimoire.Core.Layout.aligned_for_field 11085688637766865032

MojoGrimoire.Core.Layout.array_field_aligned 14965039373007634899

MojoGrimoire.Core.Layout.optional 9634104019107726025

MojoGrimoire.Core.Layout.optional_fits 10253953452053800483

MojoGrimoire.Core.Layout.occupiedBytes 2982361893450054610

MojoGrimoire.Core.Layout.occupiedBytes_eq 15119040549258125506

MojoGrimoire.Core.wrap 7298779235526811806

MojoGrimoire.Core.Layout.table 8693411980981120786

MojoGrimoire.Core.Layout.error 14594301337326519800

MojoGrimoire.Core.Layout.vector 7769207757143161980

MojoGrimoire.Core.Layout.variant 5210280223139253888
```
