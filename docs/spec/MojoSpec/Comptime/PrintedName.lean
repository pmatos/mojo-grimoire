import VersoManual
import MojoGrimoire.Comptime.PrintedName
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The name that a struct with parameters writes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.valueText
*Definition: the text of a value.* A number is followed by its type, as in
`3 : SIMD[DType.int, 1]`, and a `Bool` is `True` or `False`. A text stands in
braces with the character of code zero at its end, followed by its number of
bytes. A value of a struct is its fields in braces, in the order of their
declarations, `{1 : SIMD[DType.int, 1], True}`, and a tuple is its elements in two
pairs of braces. A `DType` is `DType.int8`. No other value has a text here.
:::

:::readable MojoGrimoire.Comptime.printedName MojoGrimoire.Comptime.libraryTypeText MojoGrimoire.Comptime.writesNoName
*Rule: the name says the parameters.* A struct with parameters writes its name
with the values of all of them in brackets, those with defaults too. A type is
written as it is two types deep in a representation, so a struct of the program
says its file: `Box[P]`, both of the file `main.mojo`, is `Box[main.P]`. A
program in which a struct would write a name with no text here is outside the
subset.
:::

:::readable MojoGrimoire.Comptime.withLibraryTypes MojoGrimoire.Comptime.meetsBound
*Definition: library types as arguments.* `Optional[Int]` or a tuple type as
the value of a parameter meets the bounds that it meets as the type of a
variable.
:::

:::readable MojoGrimoire.Comptime.passesInRegisters
*Rule: what fits in registers.* A tuple or an optional value is
`RegisterPassable` when each type that it holds is, so `Tuple[Int, Bool]` is and
`Optional[String]` is not. None is `TrivialRegisterPassable`, not even
`Optional[Int]`.
:::

```pins

MojoGrimoire.Comptime.valueText 8498185033785839905

MojoGrimoire.Comptime.printedName 13469802899791905555

MojoGrimoire.Comptime.libraryTypeText 13524512528593891099

MojoGrimoire.Comptime.writesNoName 469397283117725036

MojoGrimoire.Comptime.withLibraryTypes 14993769590102050849

MojoGrimoire.Comptime.meetsBound 1663562774625986760

MojoGrimoire.Comptime.passesInRegisters 11459952715801070674
```
