import VersoManual
import MojoGrimoire.Comptime.PrintedName
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The name that a struct with parameters writes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.valueText MojoGrimoire.Comptime.lengthText
*Definition: the text of a value.* A number is followed by its type, as in
`3 : SIMD[DType.int, 1]`, and a `Bool` is `True` or `False`. A text stands in
braces with the character of code zero at its end, followed by its number of
bytes. For the type `String` the number 2305843009213693952 follows, which says that the bytes
are those of a literal. What stands behind an address has no text in Mojo, so a list
says only its length, twice, and an array or an optional value is
`<unprintable>` in braces. A value of a struct is its fields in braces, in the order of their
declarations, `{1 : SIMD[DType.int, 1], True}`, and a tuple is its elements in two
pairs of braces. A `DType` is `DType.int8`, and a `SIMDLength` is its number alone. No other value has a text here.
:::

:::readable MojoGrimoire.Comptime.printedName MojoGrimoire.Comptime.writesNoName
*Rule: the name says the parameters.* A struct with parameters writes its name
with the values of all of them in brackets, those with defaults too. A type is
written as it is two types deep in a representation, so a struct of the program
says its file: `Box[P]`, both of the file `main.mojo`, is `Box[main.P]`. A name declared in backticks
is written without them. A
function is `<unprintable>`, and the values of a parameter that takes any number
of them are `<unprintable>, {}`. A
program in which a struct would write a name with no text here is outside the
subset.
:::

:::readable MojoGrimoire.Comptime.withLibraryTypes MojoGrimoire.Comptime.meetsBound
*Definition: library types as arguments.* `Optional[Int]` or a tuple type as
the value of a parameter meets the bounds that it meets as the type of a
variable, by what it holds (`traitParts`). So does the type of an iterator of the library that holds one of these.
:::

:::readable MojoGrimoire.Comptime.State.told? MojoGrimoire.Comptime.State.withLibrary MojoGrimoire.Comptime.tell
*Definition: one answer for several questions.* A type is often asked for one trait after
another. The declarations that it needs are then made once, and stay in use for as long
as the structs of the program are the same. No answer depends on this.
:::

```pins
MojoGrimoire.Comptime.valueText 14048140340784886592

MojoGrimoire.Comptime.printedName 16170336147104392843

MojoGrimoire.Comptime.writesNoName 469397283117725036

MojoGrimoire.Comptime.withLibraryTypes 3613664945581698405

MojoGrimoire.Comptime.meetsBound 15617649085828169430

MojoGrimoire.Comptime.lengthText 8178280225905775468

MojoGrimoire.Comptime.State.told? 17876876163712565817

MojoGrimoire.Comptime.State.withLibrary 4686560270482659564

MojoGrimoire.Comptime.tell 8647819046035824341
```
