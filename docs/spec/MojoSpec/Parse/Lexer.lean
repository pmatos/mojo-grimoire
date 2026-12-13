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
 & \mid & \mathit{string} \\
 & \mid & \mathit{symbol} \\
 & \mid & \mathsf{lineSemi}~c \\
 & \mid & \mathsf{newline} \\
 & \mid & \mathsf{indent}~c \\
 & \mid & \mathsf{dedent}
\end{array}`

A token is a name or keyword, a natural-number literal, a string literal,
a symbol, a `;` that starts a line, with the line's indentation $`c`, the
end of a logical line, or a change of indentation, where
$`\mathsf{indent}~c` gives the new indentation $`c`. Each token
carries the line it starts on, counted from 1. A syntax error, in the
tokens or in the grammar, gives a line and a message.
:::

:::readable MojoGrimoire.Parse.symbols MojoGrimoire.Parse.isNameStart MojoGrimoire.Parse.isNameChar
*Definition: symbols and names.* The symbols are listed longest first, so
that the longest symbol at a position is read: `->` before `-`, `==`
before `=`. The symbol `&` joins traits in a struct's conformance list.
The symbol `~` inverts its operand.
A name starts with a letter or `_` and continues with letters,
digits and `_`.
:::

:::readable MojoGrimoire.Parse.escapeDigits MojoGrimoire.Parse.stringEscape
*Definition: escapes.* A backslash followed by `'`, `"` or `\` gives
that character. The escapes `\a`, `\b`, `\f`, `\n`, `\r`, `\t` and `\v`
give, in order, alert, backspace, form feed, line feed, carriage return,
horizontal tab and vertical tab.

A backslash followed by one to three octal digits gives the character
with that number. The longest such sequence wins. The forms `\x`, `\u`
and `\U` take exactly two, four and eight hexadecimal digits respectively.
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
Outside a string, blanks are skipped and `#` ends the line. Digits make
an integer literal, and a name start makes a name. Quotes start a string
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

:::readable MojoGrimoire.Parse.Lexed MojoGrimoire.Parse.closeFile MojoGrimoire.Parse.lexLines MojoGrimoire.Parse.lexAll MojoGrimoire.Parse.lex
*Definition: layout.* The layout of the text is a stack of the
indentations of the enclosing blocks, starting with $`[0]`. A line deeper than the top of the
stack pushes it and starts with $`\mathsf{indent}`; a shallower line pops
every deeper indentation, with one $`\mathsf{dedent}` each, and must land on
one that is on the stack. A dedent to no indentation on the stack is a
syntax error, "a dedent to no enclosing indentation". A logical line ends with $`\mathsf{newline}`,
unless a bracket is still open: then the next line continues it, whatever
its indentation. A line that starts with a `;` changes no indentation:
it starts with $`\mathsf{lineSemi}~c`, where $`c` is its indentation. A
line that continues an open string is part of that logical line, whatever
it holds. At the end of the file every open block closes and a last
$`\mathsf{newline}` ends the tokens. A string still open there is a syntax
error, "unterminated string", on the line where it opens.

The tokens of a file (`Lexed`) keep two errors apart. An error in the
characters, such as an unterminated string or an unexpected character, ends
the tokens before the line that started the open string, or before the
offending line when no string was open. The first dedent to no indentation
on the stack closes the deeper blocks and opens one at its own indentation,
so that it is not at file scope. The tokens continue up to the final
dedents and newline (`closeFile`). `lexAll` gives both errors, and `lex`
the tokens of a file that has neither.
:::

```pins
MojoGrimoire.Parse.Tok 12525941251584833191

MojoGrimoire.Parse.Token 16025196878780415509

MojoGrimoire.Parse.SyntaxError 3950821691361451645

MojoGrimoire.Parse.symbols 15424464516115888008

MojoGrimoire.Parse.isNameStart 12145746076763411351

MojoGrimoire.Parse.isNameChar 15688081334514981233

MojoGrimoire.Parse.lexChars 8476513848368815809

MojoGrimoire.Parse.lexLine 519862990473535579

MojoGrimoire.Parse.indentation 7706377898411478886

MojoGrimoire.Parse.isBlank 6589348807452596774

MojoGrimoire.Parse.Lexed 13129974476422489918

MojoGrimoire.Parse.closeFile 307283186169179849

MojoGrimoire.Parse.lexLines 1976662648473381922

MojoGrimoire.Parse.lexAll 6744218720785272609

MojoGrimoire.Parse.lex 17285273820386171393

MojoGrimoire.Parse.escapeDigits 3093406604052247420

MojoGrimoire.Parse.stringEscape 3429327519834642033

MojoGrimoire.Parse.OpenString 806312218978061194

MojoGrimoire.Parse.scanString 16169967603171062924
```
