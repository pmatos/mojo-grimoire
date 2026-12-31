import VersoManual
import MojoGrimoire.Core.TypeLayout
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The layout of each type: readable blocks" =>

:::moduleDocs
:::

Each type has one layout, which does not depend on the value. `size_of[T]()`
and `align_of[T]()` give its two numbers.

:::readable MojoGrimoire.Core.TypeLayout MojoGrimoire.Core.numberBits MojoGrimoire.Core.numberLayout MojoGrimoire.Core.libraryLayout? MojoGrimoire.Core.typeLayout
*Definition: the layout of a type.* A number takes as many bytes as its bits
fill, so an `Int32` takes four, a `UInt128` 16, and a number of eight bits or
fewer takes one. A `Bool` takes one byte. A `String`, a list, a view, a
pointer and a function used as a value have the layouts of the byte layout rules, whatever
they hold. So have a vector, a `Dict`, a `Set`, a `Counter` and an `Error`. An array repeats the layout of its
element type. A range takes the room of its
two ends, and with a step also that of the step and of an `Int`. `None` takes no byte.

A `String`, a list, a view and a pointer leave a pattern of their bytes unused. The
other types here do not, and neither does an array of them.

A quoted literal has no layout as an element, and neither has a
struct that holds such a type, or itself, by value.
:::

:::readable MojoGrimoire.Core.holdsDescriptor MojoGrimoire.Core.isDescriptorTy MojoGrimoire.Core.lendsDescriptor
*Definition: numbers of files.* The types `RawFileDescriptor`, `FileDescriptor` and `BorrowedFileDescriptor` take
four bytes, and so does a `FileHandle`. No file has the number -1, so an `Optional` of one of the types takes four bytes too. All
but the first of them can be viewed as an open file. A struct of the program is none of them, whatever its fields are called.
:::

:::readable MojoGrimoire.Core.structLayout MojoGrimoire.Core.structLayouts
*Definition: the layout of a struct.* The fields of a struct lie in the order
of their declaration, also when a struct is declared after one that holds it.
A vector takes the bytes of its lanes, and starts at a multiple of that number.
A tuple is laid out as a struct with its elements as fields. A tuple leaves a
pattern unused where one of its elements does, and a struct of the program never does, even
if its only field is a list. The types of the library that own memory, such as
`ArcPointer`, start with a pointer and leave a pattern unused, so an `Optional` of one takes
no more room than it. So an `Optional` of a tuple with a `String` in it
takes no more room than the tuple, and an `Optional` of a struct always has a
flag. An `Optional` and a `Variant` leave no pattern unused either. A `MaybeUninit[T]` is laid out as a $`T`,
and leaves no pattern unused. `@align(n)` raises the
alignment of a struct to $`n`, and its size to a multiple of it. A smaller
$`n` changes nothing.
:::

:::readable MojoGrimoire.Core.fieldStart
*Definition: where a field starts.* The offset of a field follows from the
fields before it. In a struct with a `UInt8`, a `UInt16` and a `UInt8`, in
that order, they start at offsets zero, two and four, and the struct takes six
bytes.
:::

```pins
MojoGrimoire.Core.TypeLayout 2249467308906768550

MojoGrimoire.Core.numberBits 13951911335673861062

MojoGrimoire.Core.numberLayout 17354332555766535228

MojoGrimoire.Core.typeLayout 8994581705569280833

MojoGrimoire.Core.structLayout 4283182973004015043

MojoGrimoire.Core.structLayouts 9337408943932942137

MojoGrimoire.Core.fieldStart 1867793901071122357

MojoGrimoire.Core.libraryLayout? 17954367042966752618

MojoGrimoire.Core.holdsDescriptor 905783761252983657

MojoGrimoire.Core.lendsDescriptor 16844641464250929704

MojoGrimoire.Core.isDescriptorTy 4473415393325819721
```
