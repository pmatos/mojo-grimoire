import VersoManual
import MojoGrimoire.Check.String
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of String operations" =>

:::moduleDocs
:::

A stored `String` owns its text. A method can read a named String, one
reached through a reference or a value supplied by an earlier call.

:::readable MojoGrimoire.Check.StringOp MojoGrimoire.Check.StringOp.ofMethod MojoGrimoire.Check.stringInPlace MojoGrimoire.Check.inPlaceCall (pin := MojoGrimoire.Core.BinOp.ofMethod)
The operations `copy`, `upper`, `lower`, `byte_length`, `startswith` and
`endswith` act on the receiver. Its `__int__` and `__bool__` supply
conversions. Addition calls `__add__` and an in-place addition calls
`__iadd__`. The operator `+=` has an internal name of its own, which
gives the same operation. Both it and an in-place operator of a struct
check their destination first. The six comparison operators select the same methods as
explicit calls of `__eq__`, `__ne__`, `__lt__`, `__le__`, `__gt__`
and `__ge__`.
:::

:::readable MojoGrimoire.Check.unmodelledStringMembers MojoGrimoire.Check.stringHasMember
String declares further members that this specification does not
define yet, such as `find`, `strip`, `replace`, `join` and the
repetition `__mul__`. A use of one is outside the subset. A name that
String does not declare at all is `unknownAttribute`.
:::

:::readable MojoGrimoire.Check.stringCallee MojoGrimoire.Check.stringMethod MojoGrimoire.Check.stringOp
Once a method has been selected on a String, the call takes its receiver
first. A local name or a method of another type with the same spelling
cannot change which operation this call performs.
:::

:::readable MojoGrimoire.Check.StringOp.signature
The receiver is borrowed for reading, except for `__iadd__`, which
requires a mutable place. Both additions borrow the second String.
`__add__` returns a new String and `__iadd__` returns `None`. A
comparison borrows its second String and gives a `Bool`.

A copy or case conversion gives a String. The byte count and the integer
conversion each give an `Int`. A truth test gives a `Bool`. Each affix
test borrows a String and takes two `Int` byte bounds, including any
implicit ones. Its result is a `Bool`.
:::

```pins
MojoGrimoire.Check.StringOp 13394373427563245632

MojoGrimoire.Check.StringOp.ofMethod 16542935439389090126

MojoGrimoire.Core.BinOp.ofMethod 6994519366655477426

MojoGrimoire.Check.stringCallee 15686672487407731769

MojoGrimoire.Check.stringMethod 11749422761635668100

MojoGrimoire.Check.stringOp 11311672989145499246

MojoGrimoire.Check.StringOp.signature 18298473371551741986

MojoGrimoire.Check.stringInPlace 14021357899251519646

MojoGrimoire.Check.inPlaceCall 17462459582327573873

MojoGrimoire.Check.unmodelledStringMembers 6986172381661799352

MojoGrimoire.Check.stringHasMember 17046889133059410005
```
