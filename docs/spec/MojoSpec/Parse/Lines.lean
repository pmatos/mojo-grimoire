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

:::readable MojoGrimoire.Parse.elseBlock
*Definition: an `if` alone after `else:`.* It is not an `elif`, since its test
belongs to the `else` block (`MojoGrimoire.Core.isElif`), so a `pass` follows
it there. In `elif` the test is a block of its own.
:::

:::readable MojoGrimoire.Parse.starsPart MojoGrimoire.Parse.startsElements MojoGrimoire.Parse.targetPattern MojoGrimoire.Parse.namedParts MojoGrimoire.Parse.markParts
*Definition: assigning to parts.* What a statement binds is a pattern whose
parts may be any expressions. In $`p_1, \ldots, p_n = e`, with neither
`var` nor `ref`, each part must find a place, as a call that returns a reference
does. A line that starts with `[` is such a pattern only when `=` or a comma
follows the `]` that closes it, and an `=` stands on the line. So is a tuple before
an `=` when a list in it has a part `*p` (`starsPart`). An augmented operator there applies to the tuple, which has none.
The target of a `for` is an expression too, but its `in` is no operator of it.
:::

```pins
MojoGrimoire.Parse.exprStmt 6053811045838364170

MojoGrimoire.Parse.compoundKeywords 13057723694664159816

MojoGrimoire.Parse.ownLine 7586372047551696283

MojoGrimoire.Parse.atDocstring 1342626024192692679

MojoGrimoire.Parse.lineEnd 6035808529473441258

MojoGrimoire.Parse.emptyBody 8647727197620823249

MojoGrimoire.Parse.docstringOnly 15762128179189233087

MojoGrimoire.Parse.exprs 9921235279921015098

MojoGrimoire.Parse.exprsRest 7185271855475213826

MojoGrimoire.Parse.namedParts 14695943432144723825

MojoGrimoire.Parse.markParts 6673509662565716501

MojoGrimoire.Parse.elseBlock 3735160091627707633

MojoGrimoire.Parse.atEnd 5584173104322144393

MojoGrimoire.Parse.targetPattern 14083356098050847414

MojoGrimoire.Parse.startsElements 16673405166524954099

MojoGrimoire.Parse.starsPart 7498235047349131862
```
