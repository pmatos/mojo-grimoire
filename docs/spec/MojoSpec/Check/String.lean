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
`is_ascii_digit` count and test the text, `__mul__` repeats it,
`ascii_rjust`, `ascii_ljust` and `ascii_center` pad it, on the right,
the left or both sides, and `replace` replaces one text in it with
another. `join` writes the elements of a list or an array with the
text between them, and `format` writes its arguments into the text,
its template (`formatTemplate`). Further operations only read the text
(`TextOp`). `w.write(a, b, …)` on a String `w` appends the
text of each argument, as `print` writes it, with nothing between them:
it checks its destination first, as an in-place operator does, so a `w`
that is not mutable is `immutablePlace`, and an argument that cannot be
written is `notPrintable`.
:::

:::readable MojoGrimoire.Check.materialized
*Rule: the type of a stored literal.* A variable that a quoted literal
initializes is a `String`, unless the literal is copied explicitly, as in
`var c = "ab".copy()`, which keeps the literal's type.
:::

:::readable MojoGrimoire.Check.textArgCode MojoGrimoire.Check.decodeTextArg MojoGrimoire.Check.textArgOfCode MojoGrimoire.Check.textWriterMethod MojoGrimoire.Check.textWriterOp MojoGrimoire.Check.textWriterBase
*Writers of text.* `join` and `format` take arguments of any type that
can be written, so their operation depends on the types of the
arguments of each call. Their types are named in the callee, as
`format$NInt;|s|` for `format(1, "b")`, so that every step reads the same
operation from the name. A literal argument is
written as a String. `join` takes exactly one list or array. A call
whose arguments do not fit keeps the bare name, and is rejected
(`rejectStringMethod`).
:::

:::readable MojoGrimoire.Check.unmodelledStringMembers MojoGrimoire.Check.stringHasMember
String declares further members that this specification does not
define yet, such as `strip` and `split`. A call of one is
outside the subset. A name that String does not declare at all is
`unknownAttribute`.
:::

:::readable MojoGrimoire.Check.stringValueMembers MojoGrimoire.Check.overloadedStringMembers MojoGrimoire.Check.literalValueMembers MojoGrimoire.Check.overloadedLiteralMembers MojoGrimoire.Check.boundTextMember MojoGrimoire.Check.textMemberOutside
A method of a String or of a literal named without a call is rejected,
whether this specification defines the method or not. A method that
the type declares once is a closure, which is not supported
(`unsupportedBoundMethod`), as in `var f = s.find`. One that it
overloads, such as a String's `strip`, `split` and `__eq__`, or a
literal's `split`, is a reference to an overloaded declaration
(`ambiguousCall`), as `_ = s.__eq__` is. A literal declares `strip`
and `__eq__` once. The members that are not methods, such as the
constant `ASCII_LETTERS`, name values or types that this specification
does not have, and stay outside the subset, as does a call of a member
that this specification does not define yet (`textMemberOutside`).
:::

:::readable MojoGrimoire.Check.unmodelledLiteralMembers MojoGrimoire.Check.literalHasMember MojoGrimoire.Check.literalModelled MojoGrimoire.Check.StringOp.overloaded MojoGrimoire.Check.StringOp.literalResult
A quoted literal has a member set of its own. It shares most of the
String's operations, but lacks some, such as `replace`, `__iadd__`,
`__getitem__` and `__len__`, and a use of a name that it lacks is
`unknownAttribute`, even when String has it. The members it declares
that this specification does not define yet, such as `strip` and
`split`, are outside the subset. A literal has `join` and `format`, as a
String has. A literal's `+` and its comparisons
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

:::readable MojoGrimoire.Check.StringOp.signature MojoGrimoire.Check.StringOp.literalParam MojoGrimoire.Check.StringOp.raises MojoGrimoire.Check.missingInPlace
The receiver is borrowed for reading, except for `__iadd__`, which
requires a mutable place. Both additions borrow the second String.
`__add__` returns a new String and `__iadd__` returns `None`. A
comparison borrows its second String and gives a `Bool`.

A copy or case conversion gives a String. The byte count and the integer
conversion each give an `Int`. A truth test gives a `Bool`. Each affix
test borrows a String and takes two `Int` byte bounds, including any
implicit ones. Its result is a `Bool`.

`count` borrows a String, its `substr`, and gives an `Int`, as
`count_codepoints` does. `replace` borrows two Strings, `old` and
`new`, and gives a String; a literal lacks it. `join` borrows its list
or array, `elems`, and `format` each of its arguments, and both give a
String. The case and digit tests give a `Bool`.
`__mul__` takes an `Int` count, `n`, and gives a String. A padding
method takes an `Int` width and a fill, a space unless given, and gives
a String. The fill is a `StaticString`: only a value of a literal type
converts to it, so a String is a type mismatch (`literalParam`). So is what the
`find` of a literal looks for.
The conversion to `Int` can raise, as can `format` on a String, whose template
is only known when the program runs.
`p *= e` on a String or a literal calls `__imul__`, which neither
declares, so it is `missingMethod` (`missingInPlace`). A named call of
`__imul__` lacks the attribute.
:::

```pins
MojoGrimoire.Check.StringOp 2532007740540199847

MojoGrimoire.Check.StringOp.ofMethod 12507830860006370890

MojoGrimoire.Core.BinOp.ofMethod 6994519366655477426

MojoGrimoire.Check.stringCallee 15686672487407731769

MojoGrimoire.Check.stringMethod 18161352607131572067

MojoGrimoire.Check.stringOp 13042460260198901982

MojoGrimoire.Check.StringOp.signature 14192423257748662138

MojoGrimoire.Check.stringInPlace 14021357899251519646

MojoGrimoire.Check.inPlaceCall 5862358191667991768

MojoGrimoire.Check.unmodelledStringMembers 11705047790131848091

MojoGrimoire.Check.stringHasMember 10830920415012580173

MojoGrimoire.Check.unmodelledLiteralMembers 14310554083327165661

MojoGrimoire.Check.literalHasMember 880195898990004300

MojoGrimoire.Check.literalModelled 1359651670077305774

MojoGrimoire.Check.StringOp.overloaded 8133299572601375748

MojoGrimoire.Check.stringLiteralCallee 13466633754096337528

MojoGrimoire.Check.stringLiteralCall 15439426604519245215

MojoGrimoire.Check.StringOp.literalResult 10132286906508475476

MojoGrimoire.Check.JustifySide 403555315471680637

MojoGrimoire.Check.StringOp.literalParam 8136239571117988923

MojoGrimoire.Check.missingInPlace 6771407014629436048

MojoGrimoire.Check.textMulInPlace 5039697440177912854

MojoGrimoire.Check.literalOperatorCallee 6148047342636380891

MojoGrimoire.Check.literalOperatorCall 5703456114110121331

MojoGrimoire.Check.stringWrite 12966056774036860651

MojoGrimoire.Check.stringValueMembers 3549865062364534948

MojoGrimoire.Check.overloadedStringMembers 4332925862378997173

MojoGrimoire.Check.literalValueMembers 8311785575096021094

MojoGrimoire.Check.overloadedLiteralMembers 11321648434847062565

MojoGrimoire.Check.boundTextMember 4692820830512825702

MojoGrimoire.Check.textMemberOutside 7176814606848128757

MojoGrimoire.Check.textArgCode 4398207722061024433

MojoGrimoire.Check.decodeTextArg 4192103413329167090

MojoGrimoire.Check.textArgOfCode 9102909727374743694

MojoGrimoire.Check.textWriterMethod 1066413194894463357

MojoGrimoire.Check.textWriterOp 5184917038826424925

MojoGrimoire.Check.textWriterBase 18220711983734814300

MojoGrimoire.Check.materialized 16447005504595026372

MojoGrimoire.Check.StringOp.raises 4616619071525762586
```
