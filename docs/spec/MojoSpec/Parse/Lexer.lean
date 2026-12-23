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

Mojo, like Python, marks blocks by indentation. The end of each logical
line is the token `newline`, and a change of indentation is `indent` or
`dedent`, so that the grammar sees blocks as brackets. A line that is
empty or holds only a comment does not count. Inside parentheses or square
brackets, a line break does not end the line, and neither does one inside
a triple-quoted or continued string. A comment runs from `#` to the end
of the line. A line
whose first character is `;` changes no indentation: its `;` is a token of
its own, with the line's indentation, which the grammar reads as the end
of the simple statement on the line before, or rejects.

:::readable MojoGrimoire.Parse.Tok MojoGrimoire.Parse.Token MojoGrimoire.Parse.SyntaxError
*Definition: tokens and syntax errors.*

$$`\begin{array}{lcl}
\mathit{tok} & ::= & \mathit{name} \\
 & \mid & n \\
 & \mid & c \times 10^{p} \\
 & \mid & \mathit{string} \\
 & \mid & \mathit{symbol} \\
 & \mid & \mathsf{lineSemi}~c \\
 & \mid & \mathsf{newline} \\
 & \mid & \mathsf{indent}~c \\
 & \mid & \mathsf{dedent}
\end{array}`

A token is a name or keyword, a natural-number literal, a decimal
floating-point literal, a string literal, a symbol, a `;` that starts a line with indentation
$`c`, the end of a logical line, or a change of indentation, where
$`\mathsf{indent}~c` gives the new indentation $`c`. Each token
carries the line it starts on, counted from 1. A syntax error, in the
tokens or in the grammar, gives a line and a message.
:::

:::readable MojoGrimoire.Parse.symbols MojoGrimoire.Parse.isNameStart MojoGrimoire.Parse.isNameChar
*Definition: symbols and names.* The symbols are listed longest first, so
that the longest symbol at a position is read: `->` before `-`, `==`
before `=`. So are `**=` before `**`, and `//=` before `//`. The symbol `&` also joins
traits in a struct's conformance list. The symbol `~` inverts its operand.
A name starts with a letter or `_` and continues with letters,
digits and `_`.
:::

:::readable MojoGrimoire.Parse.grammarWords MojoGrimoire.Parse.quotedName
*Definition: names in backticks.* A word of letters, digits and `_` between
backticks is a name, whatever the word is: a keyword, `True`, `_` or a word that
starts with a digit. Around any other word the backticks change nothing.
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

:::readable MojoGrimoire.Parse.OpenString MojoGrimoire.Parse.scanString
*Definition: string literals.* A string opens with `'`, `"`, `'''` or
`"""`, taking three quotes when possible. It ends at the next unescaped
occurrence of its opening delimiter. The other kind of quote is text,
as are one or two consecutive quotes inside a triple-quoted string.
Blanks and `#` inside a string are text too.

Triple-quoted strings may span lines and retain their line breaks.
With any delimiter a backslash immediately before a line break removes
both the backslash and the break. The next line's leading spaces remain.
An ordinary string must otherwise close on its opening line.
:::

:::readable MojoGrimoire.Parse.lexChars MojoGrimoire.Parse.lexLine
*Definition: the tokens of a line.* Read characters from left to right.
Outside a string, blanks are skipped and `#` ends the line. A digit starts
a number. A letter or `_` starts a name. Quotes start a string
literal, whose token carries its opening line. A token after its closing
delimiter starts on the line where it closes, regardless of how many
line breaks the string denotes. Anything else is the longest symbol that
matches, or an error. The bracket depth counts open parentheses and square
brackets across lines.
:::

:::readable MojoGrimoire.Parse.indentation MojoGrimoire.Parse.isBlank
*Definition: indentation and blank lines.* A line's indentation is its
number of leading spaces. Outside a string, a line that is empty, or
holds only blanks and a comment, is blank and holds no token.
:::

:::readable MojoGrimoire.Parse.settleBreaks MojoGrimoire.Parse.wordsBeforeOperand MojoGrimoire.Parse.endsOperand MojoGrimoire.Parse.carriesOn
*Rule: a line break in brackets.* Such a break does not end the line, with
one exception. A line is *flush* when it is no deeper than its statement. In
the brackets of a group, a tuple, a list, `type_of(…)` or `comptime(…)`, a
flush line may give what is still needed: an operand, a comma or the closing
bracket. It may not carry on an expression that is complete, nor give an
element after a comma. So

```
var a = (1
+ 2)
```

is a syntax error at the `+`. When a call, a subscript or a signature is open
anywhere around the break, a flush line may do both.
:::

:::readable MojoGrimoire.Parse.Lexed MojoGrimoire.Parse.closeFile MojoGrimoire.Parse.lexLines MojoGrimoire.Parse.lexAll MojoGrimoire.Parse.lex
*Definition: layout.* The layout of the text is a stack of the
indentations of the enclosing blocks, starting with $`[0]`. A line deeper than the top of the
stack pushes it and starts with $`\mathsf{indent}`; a shallower line pops
every deeper indentation, with one $`\mathsf{dedent}` each, and must land on
one that is on the stack. A dedent to no indentation on the stack is a
syntax error, "a dedent to no enclosing indentation". A logical line ends with $`\mathsf{newline}`,
unless a bracket is still open: then the next line continues it, whatever
its indentation, but for the rule above. A line that starts with a `;` changes no indentation:
it starts with $`\mathsf{lineSemi}~c`, where $`c` is its indentation. A
line that continues an open string is part of that logical line, whatever
it holds. At the end of the file every open block closes and a last
$`\mathsf{newline}` ends the tokens. A string still open there is a syntax
error, "unterminated string", on the line where it opens.

The tokens of a file (`Lexed`) keep two errors apart. An error in the
characters, such as an unterminated string, an unexpected character or an
integer prefix with no digit, ends the tokens before the line that started
the open string, or before the offending line when no string was open.
The first dedent to no indentation on the stack closes the deeper blocks
and opens one at its own indentation, so that it is not at file scope.
The tokens continue up to the final dedents and newline (`closeFile`).
`lexAll` gives both errors, and `lex` the tokens of a file that has
neither.
:::

```pins
MojoGrimoire.Parse.Tok 12284426620013379683

MojoGrimoire.Parse.Token 16025196878780415509

MojoGrimoire.Parse.SyntaxError 3950821691361451645

MojoGrimoire.Parse.symbols 16474291714392651199

MojoGrimoire.Parse.isNameStart 14760847261660135944

MojoGrimoire.Parse.isNameChar 6227547630020618009

MojoGrimoire.Parse.digitValue 13651138303884730030

MojoGrimoire.Parse.scanInteger 4218337612603324533

MojoGrimoire.Parse.scanInteger.inBase 17988370414884312056

MojoGrimoire.Parse.scanInteger.digits 16934832455847984691

MojoGrimoire.Parse.lexChars 10456468326879636213

MojoGrimoire.Parse.lexLine 6243607870575604677

MojoGrimoire.Parse.indentation 8696353157246760584

MojoGrimoire.Parse.isBlank 16271072398623971701

MojoGrimoire.Parse.Lexed 13129974476422489918

MojoGrimoire.Parse.closeFile 9546945418583474089

MojoGrimoire.Parse.lexLines 16054344974073213843

MojoGrimoire.Parse.lexAll 3106722450968265066

MojoGrimoire.Parse.lex 8808642419622684669

MojoGrimoire.Parse.escapeDigits 3508280918784367033

MojoGrimoire.Parse.stringEscape 15739558306238146455

MojoGrimoire.Parse.OpenString 806312218978061194

MojoGrimoire.Parse.scanString 4603531368400449823

MojoGrimoire.Parse.scanNumber 17549419955886447730

MojoGrimoire.Parse.scanDecimal 15819445901222245666

MojoGrimoire.Parse.settleBreaks 1045549357731943160

MojoGrimoire.Parse.wordsBeforeOperand 9372677984829865501

MojoGrimoire.Parse.endsOperand 6690134386346052512

MojoGrimoire.Parse.carriesOn 7577624829691208511

MojoGrimoire.Parse.grammarWords 5084020889950670470

MojoGrimoire.Parse.quotedName 12883527286376310277
```
