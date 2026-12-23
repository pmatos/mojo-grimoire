import VersoManual
import MojoGrimoire.Parse.Lines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The pieces of a line: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.exprStmt MojoGrimoire.Parse.compoundKeywords MojoGrimoire.Parse.ownLine MojoGrimoire.Parse.atDocstring MojoGrimoire.Parse.atEnd MojoGrimoire.Parse.lineEnd MojoGrimoire.Parse.emptyBody MojoGrimoire.Parse.docstringOnly
*Definition: simple and compound statements.* A call of `print` on a line of its own is the $`\mathsf{print}` statement;
any other expression there is evaluated and its value discarded.
A compound
statement, one that starts with a keyword of `compoundKeywords`, must
stand on a line of its own: after a `;`, or on the line of a block's `:`,
it is a syntax error, "'if' statement must be on its own line" for `if`
(`ownLine`). A simple statement ends with the end of its line, or with a
`;` and then either the end of the line or another simple statement on
the same line (`lineEnd`). By the rules of layout, a `;` that starts the next
line can be such a `;` too. A string literal alone on
its line is a candidate docstring (`atDocstring`). A function's or a
struct's body that holds only its docstring, on lines of their own or on
the line of the `:`, is a syntax error, "body must not be empty", at the
docstring's last line, when any token follows it in the file. An error at
file scope is reported before it (`fileScopeError`). At the end of the file,
after which only blank lines, whitespace and comments stand, a
function's is read as $`\mathsf{pass}`, at the docstring's line, and a
struct's has no members (`docstringOnly`). On the line of the `:`, a
docstring followed by a deeper line is not the whole body, since that line
belongs to it.
:::

:::readable MojoGrimoire.Parse.exprs MojoGrimoire.Parse.exprsRest
*Definition: values on a line.* The value of a declaration, of an assignment
or of a `return` is an expression, or a tuple written without parentheses,
$`e, e` or $`e,`.
:::

:::readable MojoGrimoire.Parse.namePattern MojoGrimoire.Parse.hasElement MojoGrimoire.Parse.targetPlace MojoGrimoire.Parse.namedParts MojoGrimoire.Parse.markParts MojoGrimoire.Parse.boundIn
*Definition: patterns.*
$$`\begin{array}{lcl}
\mathit{pattern} & ::= & \mathit{part}~(,~\mathit{part})^*~,^? \\
\mathit{part} & ::= & (\mathsf{var} \mid \mathsf{ref})^?~(p \mid (\,\mathit{pattern}\,))
\end{array}`
A pattern of a single name without a comma is that name. Any other names the
parts of a tuple, and the statement or the loop that holds it stands for
several statements, all at its line. A `for` allows no comma after the last
part, except inside parentheses. A part is a name or a place that exists
already, such as `s.a` (`targetPlace`). A place with an element in it, as `xs[0]`
(`hasElement`), is outside the subset there. In $`p_1, \ldots, p_n = e`, with neither
`var` nor `ref`, each part is a place, a call that returns a reference
included. An augmented operator there applies to the tuple, which has none.
:::

```pins

MojoGrimoire.Parse.exprStmt 6053811045838364170

MojoGrimoire.Parse.compoundKeywords 2628919264049023271

MojoGrimoire.Parse.ownLine 7586372047551696283

MojoGrimoire.Parse.atDocstring 1342626024192692679

MojoGrimoire.Parse.lineEnd 6035808529473441258

MojoGrimoire.Parse.emptyBody 8647727197620823249

MojoGrimoire.Parse.docstringOnly 15762128179189233087

MojoGrimoire.Parse.exprs 9921235279921015098

MojoGrimoire.Parse.exprsRest 7185271855475213826

MojoGrimoire.Parse.namePattern 18302397083558765015

MojoGrimoire.Parse.namedParts 14138036703428009388

MojoGrimoire.Parse.markParts 6673509662565716501

MojoGrimoire.Parse.boundIn 9488832972277617623

MojoGrimoire.Parse.atEnd 5584173104322144393

MojoGrimoire.Parse.hasElement 7317675265604868091

MojoGrimoire.Parse.targetPlace 10547315653257320607
```
