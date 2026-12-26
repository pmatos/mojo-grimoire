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

:::readable MojoGrimoire.Check.StringOp MojoGrimoire.Check.JustifySide MojoGrimoire.Check.StringOp.ofMethod MojoGrimoire.Check.stringInPlace MojoGrimoire.Check.textMulInPlace MojoGrimoire.Check.inPlaceCall (pin := MojoGrimoire.Core.BinOp.ofMethod)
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
another. `append` adds a character, and `reserve_bytes` makes room (`TextChange`). `join` writes the elements of a list or an array with the
text between them, and `format` writes its arguments into the text,
its template (`formatTemplate`). Further operations only read the text
(`TextOp`). `w.write(a, b, …)` on a String `w` appends the
text of each argument, as `print` writes it, with nothing between them. It is one
of the operations that write to a writer, which have a section of their own.
:::

:::readable MojoGrimoire.Check.materialized
*Rule: the type of a stored literal.* A variable that a quoted literal
initializes is a `String`, unless the literal is copied explicitly, as in
`var c = "ab".copy()`, which keeps the literal's type.
:::

:::readable MojoGrimoire.Check.textWriterMethod MojoGrimoire.Check.textWriterOp MojoGrimoire.Check.textWriterBase
*Writers of text.* `join` and `format` take arguments of any type that
can be written, so their operation depends on the types of the
arguments of each call. Their types are named in the callee, as
`format$NInt;|s|` for `format(1, "b")`, so that every step reads the same
operation from the name. A literal argument is
written as a String. `join` takes exactly one list or array. A call
whose arguments do not fit keeps the bare name, and is rejected
(`rejectStringMethod`).
:::

:::readable MojoGrimoire.Check.textPointers
Two methods of a String give a pointer to its first byte: `unsafe_ptr` and
`unsafe_ptr_mut`. A third, `as_c_string_span`, gives a text for a C function. The section on the methods of a pointer describes them.
:::

:::readable MojoGrimoire.Check.unmodelledStringMembers MojoGrimoire.Check.stringHasMember
String declares further members that this specification does not define yet,
such as `resize`. A call of one is
outside the subset. A name that String does not declare at all is
`unknownAttribute`.
:::

:::readable MojoGrimoire.Check.stringValueMembers MojoGrimoire.Check.overloadedStringMembers MojoGrimoire.Check.literalValueMembers MojoGrimoire.Check.overloadedLiteralMembers MojoGrimoire.Check.boundTextMember MojoGrimoire.Check.calledValue? MojoGrimoire.Check.textMemberOutside
A method of a String or of a literal named without a call is rejected,
whether this specification defines the method or not. A method that
the type declares once is a closure, which is not supported
(`unsupportedBoundMethod`), as in `var f = s.find`. One that it
overloads, such as a String's `strip`, `split` and `__eq__`, or a
literal's `split`, is a reference to an overloaded declaration
(`ambiguousCall`), as `_ = s.__eq__` is. A literal declares `strip`
and `__eq__` once. A member that is not a method, such as the
constant `ASCII_LETTERS`, names a value or a type, and a call of a constant is `missingMethod`,
since it has no `__call__` (`calledValue?`). The `__len__` of a String has no use: a text has several lengths, and
naming the method or calling it with no argument is `ambiguousStringLength`. A literal has no such method. A call of a member
that this specification does not define yet is outside the subset (`textMemberOutside`).
:::

:::readable MojoGrimoire.Check.unmodelledLiteralMembers MojoGrimoire.Check.literalHasMember MojoGrimoire.Check.literalModelled MojoGrimoire.Check.StringOp.overloaded MojoGrimoire.Check.StringOp.literalResult
A quoted literal has a member set of its own. It shares most of the
String's operations, but lacks some, such as `replace`, `__iadd__`,
`__getitem__`, `__len__`, `bytes` and `grapheme_indices`, and a use of a name that it lacks is
`unknownAttribute`, even when String has it. The members it declares
that this specification does not define yet, such as `split`, are outside the subset. A literal has `join` and `format`, as a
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

:::readable MojoGrimoire.Check.stringSig MojoGrimoire.Check.StringOp.onlyView
*Rule: a view in the place of a `String`.* An operation on a text takes a view for each operand
that is a text. An operation that gives a view borrows its first operand from then on.
:::

:::readable MojoGrimoire.Check.StringOp.signature MojoGrimoire.Check.StringOp.literalParam MojoGrimoire.Check.StringOp.raises MojoGrimoire.Check.missingInPlace
The receiver is borrowed for reading, except for `__iadd__`, which
requires a mutable place, as `append` and `reserve_bytes` do. Both additions borrow the second String.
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
MojoGrimoire.Check.StringOp 18278943619699518825

MojoGrimoire.Check.StringOp.ofMethod 344701599592417578

MojoGrimoire.Core.BinOp.ofMethod 9679937071456842821

MojoGrimoire.Check.stringCallee 18029693653488498407

MojoGrimoire.Check.stringMethod 6520670438830774077

MojoGrimoire.Check.stringOp 14455946402195214492

MojoGrimoire.Check.StringOp.signature 1321921527827542605

MojoGrimoire.Check.stringInPlace 654483890710416237

MojoGrimoire.Check.inPlaceCall 1473225297724777786

MojoGrimoire.Check.unmodelledStringMembers 12521882864190920334

MojoGrimoire.Check.stringHasMember 13993268613841381932

MojoGrimoire.Check.unmodelledLiteralMembers 14367134208553746032

MojoGrimoire.Check.literalHasMember 4428756368002475171

MojoGrimoire.Check.literalModelled 3915221391953406759

MojoGrimoire.Check.StringOp.overloaded 18107611017957020586

MojoGrimoire.Check.stringLiteralCallee 6954064265452233936

MojoGrimoire.Check.stringLiteralCall 15874226606538163848

MojoGrimoire.Check.StringOp.literalResult 13523738919592262955

MojoGrimoire.Check.JustifySide 403555315471680637

MojoGrimoire.Check.StringOp.literalParam 4592467737295704052

MojoGrimoire.Check.missingInPlace 2047393225876157796

MojoGrimoire.Check.textMulInPlace 12681246465778961698

MojoGrimoire.Check.literalOperatorCallee 15884106264197478811

MojoGrimoire.Check.literalOperatorCall 15859388727565204465

MojoGrimoire.Check.stringValueMembers 9897062685012808858

MojoGrimoire.Check.overloadedStringMembers 11267608484881912457

MojoGrimoire.Check.literalValueMembers 7872603176143663460

MojoGrimoire.Check.overloadedLiteralMembers 2613651199217887370

MojoGrimoire.Check.boundTextMember 15288327467629511365

MojoGrimoire.Check.calledValue? 37306592134669587

MojoGrimoire.Check.textMemberOutside 9369398120991860217

MojoGrimoire.Check.textWriterMethod 5684101453718703871

MojoGrimoire.Check.textWriterOp 4317736592856445120

MojoGrimoire.Check.textWriterBase 7328643720266627251

MojoGrimoire.Check.materialized 6346968065090968292

MojoGrimoire.Check.StringOp.raises 18084977771893526657

MojoGrimoire.Check.textPointers 5538217608082740932

MojoGrimoire.Check.stringSig 7499543613815255578

MojoGrimoire.Check.StringOp.onlyView 8136012477547746715
```
