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
a `"""` string. A comment runs from `#` to the end of the line. A line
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
before `=`. A name starts with a letter or `_` and continues with letters,
digits and `_`.
:::

:::readable MojoGrimoire.Parse.lexChars MojoGrimoire.Parse.lexChars.close MojoGrimoire.Parse.lexLine
*Definition: the tokens of a line.* The characters of a line are read left
to right. Blanks are skipped and `#` ends the line. Digits make an integer
literal, and a name start makes a name. `"""…"""` is a string literal,
which may hold line breaks: when it is still open at the end of the
characters, there are no tokens yet, but the line where it opens, and
the next line continues them; the tokens after it are on the line where
it closes. `"…"` is a string
literal on one line. Anything else is the longest symbol that matches, or
an error. Open parentheses and square brackets are counted across lines:
the bracket depth. Each step reads at least one character, so the length
of the line bounds the steps.
:::

:::readable MojoGrimoire.Parse.indentation MojoGrimoire.Parse.isBlank MojoGrimoire.Parse.hasTripleQuote MojoGrimoire.Parse.OpenLine
*Definition: indentation and blank lines.* A line's indentation is its
number of leading spaces. A line that is empty, or holds only blanks and a
comment, is blank, and holds no token. Only a line that holds `"""` can
close a `"""` string (`hasTripleQuote`). A logical line that a `"""`
string may leave open is held with the line where it starts, its
characters read so far and those of the later lines that no `"""` closed,
the tokens of its layout, the stack and the bracket depth after them,
the line where the open string opens, and the error of its layout, if
any (`OpenLine`).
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
line that continues an open `"""` string is part of that logical line,
whatever it holds; the logical line is read again only once a line holds
`"""`, and the $`\mathsf{newline}` that ends it is on the line where the
string closes. At the end of the file every open block is closed, and a
last $`\mathsf{newline}` ends the tokens (`closeFile`); a `"""` string
still open there is a syntax error, "unterminated string", on the line
where it opens.

The tokens of a file (`Lexed`) keep two errors apart. An error in the
characters, such as an unterminated string or an unexpected character, ends
the tokens before its logical line. The first dedent to no indentation on
the stack does not: its line closes the deeper blocks and opens one at its
own indentation, so that it is not at file scope. `lexAll` gives both, and
`lex` the tokens of a file that has neither.
:::

```pins
MojoGrimoire.Parse.Tok 12525941251584833191

MojoGrimoire.Parse.Token 16025196878780415509

MojoGrimoire.Parse.SyntaxError 3950821691361451645

MojoGrimoire.Parse.symbols 10684600311084252939

MojoGrimoire.Parse.isNameStart 12145746076763411351

MojoGrimoire.Parse.isNameChar 15688081334514981233

MojoGrimoire.Parse.lexChars 9796310578500526135

MojoGrimoire.Parse.lexChars.close 10875279206002815729

MojoGrimoire.Parse.lexLine 3465602680117476515

MojoGrimoire.Parse.indentation 7706377898411478886

MojoGrimoire.Parse.isBlank 6589348807452596774

MojoGrimoire.Parse.Lexed 13129974476422489918

MojoGrimoire.Parse.closeFile 307283186169179849

MojoGrimoire.Parse.lexLines 17100416672969766955

MojoGrimoire.Parse.lexAll 6502968433896308202

MojoGrimoire.Parse.lex 8704472830119785865

MojoGrimoire.Parse.hasTripleQuote 8492832387501087928

MojoGrimoire.Parse.OpenLine 4309011051078436582
```
