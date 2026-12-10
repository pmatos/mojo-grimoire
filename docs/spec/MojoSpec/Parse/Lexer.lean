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
brackets, a line break does not end the line. A comment runs from `#` to
the end of the line.

:::readable MojoGrimoire.Parse.Tok MojoGrimoire.Parse.Token MojoGrimoire.Parse.SyntaxError
*Definition: tokens and syntax errors.*

$$`\begin{array}{lcl}
\mathit{tok} & ::= & \mathit{name} \\
 & \mid & n \\
 & \mid & \mathit{string} \\
 & \mid & \mathit{symbol} \\
 & \mid & \mathsf{newline} \\
 & \mid & \mathsf{indent} \\
 & \mid & \mathsf{dedent}
\end{array}`

A token is a name or keyword, a natural-number literal, a string literal,
a symbol, the end of a logical line, or a change of indentation. Each token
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
literal, and a name start makes a name. `"""…"""` is a docstring, which
must close on its line, and `"…"` a string literal. Anything else is the
longest symbol that matches, or an error. Open parentheses and square
brackets are counted across lines: the bracket depth. Each step reads at
least one character, so the length of the line bounds the steps.
:::

:::readable MojoGrimoire.Parse.indentation MojoGrimoire.Parse.isBlank
*Definition: indentation and blank lines.* A line's indentation is its
number of leading spaces. A line that is empty, or holds only blanks and a
comment, is blank, and holds no token.
:::

:::readable MojoGrimoire.Parse.lexLines MojoGrimoire.Parse.lex
*Definition: layout.* The layout of the text is a stack of the
indentations of the enclosing blocks, starting with $`[0]`. A line deeper than the top of the
stack pushes it and starts with $`\mathsf{indent}`; a shallower line pops
every deeper indentation, with one $`\mathsf{dedent}` each, and must land on
one that is on the stack. A logical line ends with $`\mathsf{newline}`,
unless a bracket is still open: then the next line continues it, whatever
its indentation. At the end of the file every open block is closed, and
a last $`\mathsf{newline}` ends the tokens.
:::

```pins
MojoGrimoire.Parse.Tok 10044012518074616997

MojoGrimoire.Parse.Token 16025196878780415509

MojoGrimoire.Parse.SyntaxError 3950821691361451645

MojoGrimoire.Parse.symbols 18053386615450335334

MojoGrimoire.Parse.isNameStart 12145746076763411351

MojoGrimoire.Parse.isNameChar 15688081334514981233

MojoGrimoire.Parse.lexChars 16302807383084936616

MojoGrimoire.Parse.lexChars.close 10875279206002815729

MojoGrimoire.Parse.lexLine 14954751200638112103

MojoGrimoire.Parse.indentation 7706377898411478886

MojoGrimoire.Parse.isBlank 6589348807452596774

MojoGrimoire.Parse.lexLines 777393752271233686

MojoGrimoire.Parse.lex 10521590230798581006
```
