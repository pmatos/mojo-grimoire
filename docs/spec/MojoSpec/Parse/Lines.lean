import VersoManual
import MojoGrimoire.Parse.Lines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The pieces of a line: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.exprStmt MojoGrimoire.Parse.compoundKeywords MojoGrimoire.Parse.ownLine MojoGrimoire.Parse.atDocstring MojoGrimoire.Parse.lineEnd MojoGrimoire.Parse.emptyBody MojoGrimoire.Parse.docstringOnly
*Definition: simple and compound statements.* A call of `print` on a line of its own is the $`\mathsf{print}` statement;
any other expression there is evaluated and its value discarded.
A compound
statement, one that starts with a keyword of `compoundKeywords`, must
stand on a line of its own: after a `;`, or on the line of a block's `:`,
it is a syntax error, "'if' statement must be on its own line" for `if`
(`ownLine`). A simple statement ends with the end of its line, or with a
`;` and then either the end of the line or another simple statement on
the same line (`lineEnd`). A `;` that starts the next line is such a `;`
when its column is greater than the context: the column of the innermost
`if`, `def` or `struct` around the statement. A string literal alone on
its line is a candidate docstring (`atDocstring`). A function's or a
struct's body that holds only its docstring, on lines of their own or on
the line of the `:`, is a syntax error, "body must not be empty", at the
docstring's last line, when any token follows it in the file. An error at
file scope is reported before it (`fileScopeError`). At the end of the file,
after which only blank lines, whitespace and comments stand, a
function's is read as $`\mathsf{pass}`, at the docstring's line, and a
struct's has no members (`docstringOnly`). On the line of the `:`, a
docstring followed by a deeper line, or by a line that starts with `;`,
is not the whole body, and that line is a syntax error.
:::

:::readable MojoGrimoire.Parse.exprs MojoGrimoire.Parse.exprsRest
*Definition: values on a line.* The value of a declaration, of an assignment
or of a `return` is an expression, or a tuple written without parentheses,
$`e, e` or $`e,`.
:::

:::readable MojoGrimoire.Parse.namePattern MojoGrimoire.Parse.namedParts MojoGrimoire.Parse.markParts MojoGrimoire.Parse.boundIn
*Definition: patterns.*
$$`\begin{array}{lcl}
\mathit{pattern} & ::= & \mathit{part}~(,~\mathit{part})^*~,^? \\
\mathit{part} & ::= & x \mid (\,\mathit{pattern}\,)
\end{array}`
A pattern of a single name without a comma is that name. Any other names the
parts of a tuple, and the statement or the loop that holds it stands for
several statements, all at its line. A `for` allows no comma after the last
part, except inside parentheses. In $`p_1, \ldots, p_n = e`, with neither
`var` nor `ref`, each part is a place, a call that returns a reference
included. An augmented operator there applies to the tuple, which has none.
:::

```pins

MojoGrimoire.Parse.exprStmt 10520813088441761447

MojoGrimoire.Parse.compoundKeywords 8921904498852462353

MojoGrimoire.Parse.ownLine 68833406304415485

MojoGrimoire.Parse.atDocstring 16527382828549451081

MojoGrimoire.Parse.lineEnd 10524153563242887110

MojoGrimoire.Parse.emptyBody 14400839984932252793

MojoGrimoire.Parse.docstringOnly 6797765923486382213

MojoGrimoire.Parse.exprs 5617260248451099065

MojoGrimoire.Parse.exprsRest 13638237243718600602

MojoGrimoire.Parse.namePattern 13487763638094009021

MojoGrimoire.Parse.namedParts 15311292998264952708

MojoGrimoire.Parse.markParts 15299336206869805544

MojoGrimoire.Parse.boundIn 6405979686010381129
```
