import VersoManual
import MojoGrimoire.Parse.Lexer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Lexer`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Lexical structure: readable blocks" =>

:::moduleDocs
:::

The text of a program, a `.mojo` file, is a sequence of tokens.

Mojo, like Python, marks blocks by indentation. Each line of the text that
holds a token starts with the token `indent`, which gives its column, and
ends with `newline`. The section on layout says which of these lines form a
statement and which statements form a block. A line that is empty or holds
only a comment does not count. A comment runs from `#` to the end of the
line. A backslash at the end of a line joins the next line to it, and so
does a string that is open there.

:::readable MojoGrimoire.Parse.Tok MojoGrimoire.Parse.Token MojoGrimoire.Parse.SyntaxError MojoGrimoire.Parse.raiseOutside
*Definition: tokens and syntax errors.*

$$`\begin{array}{lcl}
\mathit{tok} & ::= & \mathit{name} \\
 & \mid & n \\
 & \mid & c \times 10^{p} \\
 & \mid & \mathit{string} \\
 & \mid & \mathit{symbol} \\
 & \mid & \mathsf{newline} \\
 & \mid & \mathsf{indent}~c \\
 & \mid & \mathsf{dedent}
\end{array}`

A token is a name or keyword, a natural-number literal, a decimal
floating-point literal, a string literal, a symbol, the end of a line, the
start of a line or of a block, or the end of a block. In
$`\mathsf{indent}~c`, $`c` is a column. Each token
carries the line it starts on, counted from 1. A syntax error, in the
tokens or in the grammar, gives a line and a message. A `raise` that no function holds is found with the syntax
errors, and has a message of its own.
:::

:::readable MojoGrimoire.Parse.reservedWords MojoGrimoire.Parse.keywords
*Definition: keywords.* A keyword is a word that is no name. Some have a
meaning in this specification, and others are reserved for statements and
expressions that it leaves out, or for later. The word `alias` is a name.
:::

:::readable MojoGrimoire.Parse.symbols MojoGrimoire.Parse.isNameStart MojoGrimoire.Parse.isNameChar
*Definition: symbols and names.* The symbols are listed longest first, so
that the longest symbol at a position is read: `->` before `-`, `==`
before `=`. So are `**=` before `**`, `//=` before `//`, and `...` before `.`.
The symbol `&` also joins traits in a struct's conformance list. The symbol
`~` inverts its operand. A name starts with a letter or `_` and continues
with letters, digits and `_`. Braces also stand in
patterns.
:::

:::readable MojoGrimoire.Parse.reservedNames MojoGrimoire.Parse.quotedName
*Definition: names in backticks.* Any text on one line between backticks is a name,
whatever it is: a keyword, `True`, `_`, a word that starts with a digit, or `a b`, with
a space or a sign in it. Around a word that is not reserved the backticks change
nothing, so `mut` in backticks is still the convention where one may stand.
:::

:::readable MojoGrimoire.Parse.mlirWords MojoGrimoire.Parse.insideMlir
*Definition: the words of inline MLIR.* These are `__mlir_type`, `__mlir_attr` and `__mlir_op`. In the brackets after one
of them, a name between backticks is a text of MLIR, which may be empty.
:::

:::readable MojoGrimoire.Parse.digitValue MojoGrimoire.Parse.scanInteger MojoGrimoire.Parse.scanInteger.inBase MojoGrimoire.Parse.scanInteger.digits
*Integer literals.* Each literal denotes an exact natural number.
The sign in `-0xF` is a separate operator. A decimal literal starts with
a nonzero digit, or consists entirely of zeros, ignoring underscores.
The prefixes `0b`, `0o` and `0x` select binary, octal and hexadecimal.
The prefix letter may be upper case. Each prefix requires at least one
digit of that base. In hexadecimal, `a` through `f` and `A` through `F`
stand for ten through fifteen.

Underscores may repeat, follow a prefix or end a literal. For example,
`1__5_`, `0B_1111`, `0o17` and `0Xf` all denote fifteen. An initial
underscore starts a name. Read as many digits of the base and underscores
as possible. In `0x1e+2`, the `e` is a digit, so the sum is thirty-two.

A nonzero digit immediately after an initial `0` is a syntax error. A
run of zeros and underscores ends before a nonzero digit, so `007` and
`0_7` each give two adjacent numbers, a syntax error where a single
argument is expected. In the same way, `0b102` gives two numbers, but
`0b2` has no binary digit and is an error in the text itself.

:::

:::readable MojoGrimoire.Parse.scanNumber (pin := MojoGrimoire.Parse.scanInteger) (pin := MojoGrimoire.Parse.scanDecimal)
*Integer or floating-point.* A number is a floating-point literal when a
decimal point or an exponent is attached to its digits, and an integer
literal otherwise.

A fraction or exponent cannot be attached to a prefixed integer. In
`0xff.copy()` and `0b1e2`, the initial zero stands alone, followed by
a name. A call with either as its argument fails on the line of the
prefix. In `01.1` the initial `01` is already an error, while the digits
after the dot in `1.01` or after the sign in `1e-01` may start with zero.

A dot immediately after a decimal numeral or immediately before a
fractional digit is a decimal point. In `1_2.copy()` the point belongs
to the number, so `copy` starts a new name. In `1_2 .copy()` and
`(1_2).copy()` the dot introduces a member name. After any point
attached to a number, groups of three dots stay together. Thus in
`...01` the `01` starts a new integer, while in `....01` the fourth
dot starts a fractional part.
:::

:::readable MojoGrimoire.Parse.escapeDigits MojoGrimoire.Parse.stringEscape
*Definition: escapes.* A backslash followed by `'`, `"` or `\` gives
that character. The escapes `\a`, `\b`, `\f`, `\n`, `\r`, `\t` and `\v`
give, in order, alert, backspace, form feed, line feed, carriage return,
horizontal tab and vertical tab.

A backslash followed by one to three octal digits gives the character
with that number. The longest such sequence wins. The forms `\x`, `\u`
and `\U` take exactly two, four and eight hexadecimal digits respectively.
An underscore never counts as part of a numeric escape.
All three denote a Unicode scalar value, as does an octal escape.
For example, `\xE9`, `\351` and `\u00E9` all denote `é`.
A short hexadecimal escape, a surrogate, a value above `U+10FFFF` or
an unknown escape is a syntax error. A closed string reports the last
such error, on the line of its backslash except for a malformed `\x`
escape, which names the opening line. An unterminated string reports
only its missing delimiter.
:::

:::readable MojoGrimoire.Parse.OpenString MojoGrimoire.Parse.prefixedString MojoGrimoire.Parse.scanString
*Definition: string literals.* A string opens with `'`, `"`, `'''` or
`"""`, taking three quotes when possible. It ends at the next unescaped
occurrence of its opening delimiter. The other kind of quote is text,
as are one or two consecutive quotes inside a triple-quoted string.
Blanks and `#` inside a string are text too.

Triple-quoted strings may span lines and retain their line breaks.
With any delimiter a backslash immediately before a line break removes
both the backslash and the break. The next line's leading spaces remain.
An ordinary string must otherwise close on its opening line.

After the prefix `r` or `R` a string is raw: a backslash and the character
after it both belong to its text. A quote after a backslash does not close
it.

After the prefix `t` or `T` a string is a t-string, and with both letters, in
either order, a raw t-string. In its text `{{` stands for `{` and `}}` for `}`.
A single `{` starts a hole, which ends at the `}` that closes it, and the text
goes on after that. A single `}` in the text is a syntax error. An unknown
escape stands for the character after its backslash: `t"\q"` is `q`.
:::

:::readable MojoGrimoire.Parse.templateOpen MojoGrimoire.Parse.templateClose
*Definition: the tokens of a t-string.* A t-string is a sequence of tokens: one
that opens it, its first text, and one that closes it. Between the last two
stand, for each hole, a `{`, the tokens of the expression, a `}` and the text
up to the next hole or the end. So a hole may hold strings with the same quotes,
other t-strings, line breaks and comments. For example, `t"a{x}b"` is the
opening token, the text `a`, `{`, `x`, `}`, the text `b` and the closing token.
:::

:::readable MojoGrimoire.Parse.Spot MojoGrimoire.Parse.Spot.push MojoGrimoire.Parse.Spot.mixes
*Definition: the column of a line.* The column of a line is the number of
blanks before its first token, where a tab counts as one. Tabs and spaces may
not be mixed: the blanks of a line must begin with all those of the last line
that had a token, or be the beginning of them. Otherwise the line is a syntax
error, even in brackets. A NUL character counts for nothing.
:::

:::readable MojoGrimoire.Parse.joinedLine MojoGrimoire.Parse.lexChars MojoGrimoire.Parse.lexLines MojoGrimoire.Parse.Lexed
*Definition: the tokens of the lines.* Read characters from left to right.
Blanks are skipped, and `#` skips the rest of the line. A digit starts a
number, and so does a dot before a digit. A letter or `_` starts a name. Quotes
start a string literal, whose token carries its opening line. A token after
its closing delimiter starts on the line where it closes, regardless of how
many line breaks the string denotes. Anything else is the longest symbol
that matches, or an error.

A line feed ends a line, and so do a form feed, a vertical tab and a carriage
return with no line feed after it. A backslash that only blanks separate from
the line feed joins the next line, which then has neither an `indent` nor a
`newline` before it. A backslash anywhere else outside a string is an error.

The first error in the characters ends the tokens. It is kept beside them
(`fileError`), since an error at file scope before it is reported first.
:::

```pins
MojoGrimoire.Parse.Tok 17012999407689313578

MojoGrimoire.Parse.Token 16025196878780415509

MojoGrimoire.Parse.SyntaxError 3950821691361451645

MojoGrimoire.Parse.symbols 16110591866768713047

MojoGrimoire.Parse.isNameStart 14760847261660135944

MojoGrimoire.Parse.isNameChar 6227547630020618009

MojoGrimoire.Parse.digitValue 13651138303884730030

MojoGrimoire.Parse.scanInteger 4218337612603324533

MojoGrimoire.Parse.scanInteger.inBase 17988370414884312056

MojoGrimoire.Parse.scanInteger.digits 16934832455847984691

MojoGrimoire.Parse.lexChars 17776952507249864977

MojoGrimoire.Parse.Lexed 10729615270817283507

MojoGrimoire.Parse.lexLines 11473473855733654681

MojoGrimoire.Parse.escapeDigits 3508280918784367033

MojoGrimoire.Parse.stringEscape 15739558306238146455

MojoGrimoire.Parse.scanString 12151558655252464319

MojoGrimoire.Parse.scanNumber 17549419955886447730

MojoGrimoire.Parse.scanDecimal 15819445901222245666

MojoGrimoire.Parse.reservedWords 3170745568566422414

MojoGrimoire.Parse.keywords 13182644082259371033

MojoGrimoire.Parse.Spot 2093444840652741880

MojoGrimoire.Parse.Spot.push 17126193395024538749

MojoGrimoire.Parse.Spot.mixes 5211303168820393405

MojoGrimoire.Parse.joinedLine 13899254675806699478

MojoGrimoire.Parse.quotedName 6503133282587410821

MojoGrimoire.Parse.reservedNames 9282424629528557192

MojoGrimoire.Parse.OpenString 7946378293205358118

MojoGrimoire.Parse.prefixedString 16530893602354109549

MojoGrimoire.Parse.templateOpen 18011681577832867480

MojoGrimoire.Parse.templateClose 8035894152466978767

MojoGrimoire.Parse.raiseOutside 8951016189763771721

MojoGrimoire.Parse.mlirWords 8651408687812117602

MojoGrimoire.Parse.insideMlir 17781559287727883179
```
