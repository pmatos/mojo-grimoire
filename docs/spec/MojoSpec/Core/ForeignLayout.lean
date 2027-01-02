import VersoManual
import MojoGrimoire.Core.ForeignLayout
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "How values cross to C: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.ForeignPart MojoGrimoire.Core.foreignDepth MojoGrimoire.Core.layoutsIn MojoGrimoire.Core.foreignParts
*Definition: the parts of a value.* A value is made of numbers and addresses, and each
lies at a byte of the value (`typeLayout`). An `Optional` has what it holds, and after it a
`Bool` that says whether it holds something. An `Optional` of a `RawFileDescriptor`, or of another type for the number of
a file, has only the number, which is -1 when it holds nothing. A `StaticString` has the address of its text and
the number of its bytes, and a view has the address of what it shows and its length. A variant, a vector, and what keeps its elements elsewhere have no
parts here, so a call that passes one is outside the subset.
:::

:::readable MojoGrimoire.Core.passesWhole MojoGrimoire.Core.wholeKind? MojoGrimoire.Core.bytesKind MojoGrimoire.Core.foreignLimit MojoGrimoire.Core.foreignKinds
*Rule: the kinds of a value.* A number, a pointer, a function and an `Optional` of a
pointer pass as they are, and `None` passes nothing. Any other value passes its bytes, eight at
a time. The bytes between its parts, and those that fill it up to its size, count as well.

- Eight bytes are a word, whatever lies in them. So `(Int32, Int32)` passes the same as an
  `Int`, and a struct that holds a pointer passes a word and no address.
- Eight bytes that hold only floating-point numbers are a `Float64`, and four such bytes at
  the end are a `Float32`. So `(Float32, Float32)` passes the same as a `Float64`.
- Of what is left at the end, five to seven bytes are a word too, three or four are 32 bits, and
  one or two bytes are of a kind that no number has.

A value of more than 16 bytes crosses in memory. Two such values are of one kind only if they
have the same type: `(Int, Int, Int)` and an array of three `Int` are two kinds.
:::

:::readable MojoGrimoire.Core.foreignRegisters MojoGrimoire.Core.ForeignKind.isFloating MojoGrimoire.Core.ForeignKind.inMemory MojoGrimoire.Core.argumentKinds
*Rule: the kinds of the arguments of a call.* Six registers take the words and addresses that a
call passes, and eight others its floating-point numbers. A struct, a tuple or an array
that no longer fits in what the arguments before it leave crosses in memory as a whole.
So after five arguments of type `Int`, the pair `(6, 7)` is not the same as the two arguments
`6` and `7`, which it is after four. A result that crosses in memory takes the first register, for the address of its place.
:::

```pins
MojoGrimoire.Core.ForeignPart 15670958483701025639

MojoGrimoire.Core.foreignDepth 14262368236175305799

MojoGrimoire.Core.layoutsIn 9685101621909312559

MojoGrimoire.Core.foreignParts 5536922338902455700

MojoGrimoire.Core.passesWhole 12970967365836348621

MojoGrimoire.Core.wholeKind? 11379864465295686041

MojoGrimoire.Core.bytesKind 13265433159490812679

MojoGrimoire.Core.foreignLimit 7093106664059672964

MojoGrimoire.Core.foreignKinds 9983554728071023805

MojoGrimoire.Core.foreignRegisters 3534868002048926010

MojoGrimoire.Core.ForeignKind.isFloating 4476405464049864683

MojoGrimoire.Core.ForeignKind.inMemory 9829226064639588032

MojoGrimoire.Core.argumentKinds 17497830870566797995
```
