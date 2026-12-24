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
For example, a list of one struct with a `Bool` and an `Int` occupies 16
bytes, and a list of three `Bool`s occupies three. A list of three
`String`s occupies 72 bytes even if every `String` in it is empty.

:::readable MojoGrimoire.Check.byteLengthName MojoGrimoire.Check.byteLengthSize MojoGrimoire.Check.sizedMethodName
*Definition: the size that a call carries.* The result of `byte_length`
depends on the element type, which a list value does not hold. So a call
of `byte_length` on a list is named with the size $`k` of its element
type, `byte_length$`$`k`, and the size is read back from the name. Any
other method, and a receiver that is no list, keeps its name.
:::

```pins
MojoGrimoire.Check.byteLengthName 1875626092711149052

MojoGrimoire.Check.byteLengthSize 15866815264588251249

MojoGrimoire.Check.sizedMethodName 16530904881187201141
```
