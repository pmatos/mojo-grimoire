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

:::readable MojoGrimoire.Parse.namedParts MojoGrimoire.Parse.markParts
*Definition: assigning to parts.* In $`p_1, \ldots, p_n = e`, with neither
`var` nor `ref`, each part is a place, a call that returns a reference
included. An augmented operator there applies to the tuple, which has none.
:::

```pins

MojoGrimoire.Parse.exprStmt 6053811045838364170

MojoGrimoire.Parse.compoundKeywords 2628919264049023271

MojoGrimoire.Parse.ownLine 7586372047551696283

MojoGrimoire.Parse.atDocstring 1342626024192692679

MojoGrimoire.Parse.lineEnd 12270537714188885882

MojoGrimoire.Parse.emptyBody 8647727197620823249

MojoGrimoire.Parse.docstringOnly 2334292704040325422

MojoGrimoire.Parse.exprs 9921235279921015098

MojoGrimoire.Parse.exprsRest 14722041429088770193

MojoGrimoire.Parse.namedParts 2465389705654050976

MojoGrimoire.Parse.markParts 6673509662565716501

```
