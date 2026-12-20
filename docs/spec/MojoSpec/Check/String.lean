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

:::readable MojoGrimoire.Check.StringOp MojoGrimoire.Check.JustifySide MojoGrimoire.Check.StringOp.ofMethod MojoGrimoire.Check.stringInPlace MojoGrimoire.Check.stringWrite MojoGrimoire.Check.textMulInPlace MojoGrimoire.Check.inPlaceCall (pin := MojoGrimoire.Core.BinOp.ofMethod)
The operations `copy`, `upper`, `lower`, `byte_length`, `startswith` and
`endswith` act on the receiver. Its `__int__` and `__bool__` supply
conversions. Addition calls `__add__` and an in-place addition calls
`__iadd__`. The operator `+=` has an internal name of its own, which
gives the same operation, and so has `*=` on text, which has no
operation. These and an in-place operator of a struct check their
destination first. The six comparison operators select the same methods as
explicit calls of `__eq__`, `__ne__`, `__lt__`, `__le__`, `__gt__`
and `__ge__`. `count`, `count_codepoints`, `isupper`, `islower` and
`is_ascii_digit` count and test the text, `__mul__` repeats it, and
`ascii_rjust`, `ascii_ljust` and `ascii_center` pad it, on the right,
the left or both sides. `w.write(a, b, …)` on a String `w` appends the
text of each argument, as `print` writes it, with nothing between them:
it checks its destination first, as an in-place operator does, so a `w`
that is not mutable is `immutablePlace`, and an argument that cannot be
written is `notPrintable`.
:::

:::readable MojoGrimoire.Check.unmodelledStringMembers MojoGrimoire.Check.stringHasMember
String declares further members that this specification does not
define yet, such as `find`, `strip`, `replace` and `join`. A use of
one is outside the subset. A name that
String does not declare at all is `unknownAttribute`.
:::

:::readable MojoGrimoire.Check.unmodelledLiteralMembers MojoGrimoire.Check.literalHasMember MojoGrimoire.Check.literalModelled MojoGrimoire.Check.StringOp.overloaded MojoGrimoire.Check.StringOp.literalResult
A quoted literal has a member set of its own. It shares most of the
String's operations, but lacks some, such as `replace`, `__iadd__`,
`__getitem__` and `__len__`, and a use of a name that it lacks is
`unknownAttribute`, even when String has it. The members it declares
that this specification does not define yet, such as `find`, `join` and
`format`, are outside the subset. A literal's `+` and its comparisons
and its `*` are overloaded, so an operand that fits none of them is
`noMatchingMethod`. The copy of a literal is the same literal, and the
sum of two literals is the literal of their joined text, however they
nest (`StringOp.literalResult`).
:::

:::readable MojoGrimoire.Check.stringCallee MojoGrimoire.Check.stringLiteralCallee MojoGrimoire.Check.literalOperatorCallee MojoGrimoire.Check.literalOperatorCall MojoGrimoire.Check.stringLiteralCall MojoGrimoire.Check.stringMethod MojoGrimoire.Check.stringOp
Once a method has been selected on a String or a quoted literal, the
call takes its receiver first. A literal's methods are named apart from
a String's, and an operator on a literal apart from a named call of the
same method, since only the operator is overloaded. A local name or a method of another type with the same spelling
cannot change which operation this call performs.
:::

:::readable MojoGrimoire.Check.StringOp.signature MojoGrimoire.Check.StringOp.literalParam MojoGrimoire.Check.missingInPlace
The receiver is borrowed for reading, except for `__iadd__`, which
requires a mutable place. Both additions borrow the second String.
`__add__` returns a new String and `__iadd__` returns `None`. A
comparison borrows its second String and gives a `Bool`.

A copy or case conversion gives a String. The byte count and the integer
conversion each give an `Int`. A truth test gives a `Bool`. Each affix
test borrows a String and takes two `Int` byte bounds, including any
implicit ones. Its result is a `Bool`.

`count` borrows a String, its `substr`, and gives an `Int`, as
`count_codepoints` does. The case and digit tests give a `Bool`.
`__mul__` takes an `Int` count, `n`, and gives a String. A padding
method takes an `Int` width and a fill, a space unless given, and gives
a String. The fill is a `StaticString`: only a value of a literal type
converts to it, so a String is a type mismatch (`literalParam`).
`p *= e` on a String or a literal calls `__imul__`, which neither
declares, so it is `missingMethod` (`missingInPlace`). A named call of
`__imul__` lacks the attribute.
:::

```pins
MojoGrimoire.Check.StringOp 7181732016261015542

MojoGrimoire.Check.StringOp.ofMethod 2798791396168039767

MojoGrimoire.Core.BinOp.ofMethod 6994519366655477426

MojoGrimoire.Check.stringCallee 15686672487407731769

MojoGrimoire.Check.stringMethod 18161352607131572067

MojoGrimoire.Check.stringOp 4563316536124320658

MojoGrimoire.Check.StringOp.signature 8023364004662457841

MojoGrimoire.Check.stringInPlace 14021357899251519646

MojoGrimoire.Check.inPlaceCall 5862358191667991768

MojoGrimoire.Check.unmodelledStringMembers 5016424843095576336

MojoGrimoire.Check.stringHasMember 9639480077631259442

MojoGrimoire.Check.unmodelledLiteralMembers 12071031330281265576

MojoGrimoire.Check.literalHasMember 2386881309374165369

MojoGrimoire.Check.literalModelled 8768160350386155839

MojoGrimoire.Check.StringOp.overloaded 8959848983743755611

MojoGrimoire.Check.stringLiteralCallee 13466633754096337528

MojoGrimoire.Check.stringLiteralCall 15439426604519245215

MojoGrimoire.Check.StringOp.literalResult 1530013410058549042

MojoGrimoire.Check.JustifySide 403555315471680637

MojoGrimoire.Check.StringOp.literalParam 16032457855867677928

MojoGrimoire.Check.missingInPlace 6771407014629436048

MojoGrimoire.Check.textMulInPlace 5039697440177912854

MojoGrimoire.Check.literalOperatorCallee 6148047342636380891

MojoGrimoire.Check.literalOperatorCall 5703456114110121331

MojoGrimoire.Check.stringWrite 12966056774036860651
```
