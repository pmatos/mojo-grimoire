import VersoManual
import MojoGrimoire.Parse.Block
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Block`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Statements and blocks: readable blocks" =>

:::moduleDocs
:::

The syntax of statements and blocks.

A block follows a `:`: either simple statements on the same line, or
statements on the lines after it, indented further. Simple statements
share a line when `;` separates them, and a `;` may end the line. A `;`
where a statement starts, `;;` and `return;` are syntax errors, and so is
a compound statement after a `;` or on the line of a block's `:`. A `;`
that starts a line ends the simple statement on the line before, as a `;`
on that line would, when it stands further right than the innermost `if`,
`def` or `struct` around that statement. Neither `while` nor `for` counts.
Elsewhere it is a `;` where a statement starts. `elif` is an `if` in
the `else` block. `print(…)` is a statement of its own, and `x += e`,
`x -= e` and `x *= e` are calls of the callees `+=`, `-=` and `*=` with
`x` and `e`, which inference replaces: by `x.__iadd__(e)` when `x` is a
struct, and otherwise by `x = x + e`, `x = x - e` or `x = x * e`.
No name of a program is such a callee. `_ = e` is the statement
`discard e`, and so is `var _ = e`, which declares nothing, so that a
read of `_` after either is `unknownVariable`. `ref _ = e` is the same
statement. The typed discard `_: T = e`, also written `var _: T = e`, and
`_: T` and `var _: T` are declarations named `_`, which declare nothing
either. A bare `var _` is a read of `_`. A free function, a struct or a
field cannot be named `_`. An expression beginning with unary `-`, `+`, `~` or
`not` is also an expression statement. `break` and `continue` are the
statements $`\mathsf{break}` and $`\mathsf{continue}`. A string literal alone on a
line is skipped. When it starts a function's body it is the function's
docstring, which is no statement; any other is a statement whose value
is discarded. The line where each statement starts is recorded with its
function, for the check of the constructs outside the subset
(`MojoGrimoire.Parse.Subset`).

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

:::readable MojoGrimoire.Parse.simpleStmt MojoGrimoire.Parse.exprTail MojoGrimoire.Parse.patternRest MojoGrimoire.Parse.simpleStmts MojoGrimoire.Parse.stmt MojoGrimoire.Parse.ifRest MojoGrimoire.Parse.block MojoGrimoire.Parse.stmts MojoGrimoire.Parse.exprs MojoGrimoire.Parse.exprsRest
*Definition: statements and blocks.*

$$`\begin{array}{lcl}
s & ::= & \mathsf{pass} \mid \mathsf{break} \mid \mathsf{continue} \mid \mathsf{return}~e^? \\
 & \mid & \mathsf{var}~\mathit{pattern}~(:\mathit{type})^?~(= e)^? \mid \mathsf{ref}~\mathit{pattern} = e \mid \_ : \mathit{type}~(= e)^? \\
 & \mid & p = e \mid p, \ldots, p = e \mid p \mathrel{\mathit{op}{=}} e \mid e \\
 & \mid & \mathsf{raise}~e^? \\
 & \mid & \mathsf{if}~e~\mathit{block}~(\mathsf{elif}~e~\mathit{block})^*~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{while}~e~\mathit{block} \\
 & \mid & \mathsf{for}~(\mathsf{var} \mid \mathsf{ref})^?~\mathit{pattern}~\mathsf{in}~e~\mathit{block} \\
 & \mid & \mathsf{try}~\mathit{block}~(\mathsf{except}~x^?~\mathit{block}~(\mathsf{else}~\mathit{block})^?)^?~(\mathsf{finally}~\mathit{block})^? \\
\mathit{line} & ::= & s~(;~s)^*~;^?~\mathsf{newline} \\
\mathit{block} & ::= & :~\mathit{line} \mid :~\mathsf{newline}~\mathsf{indent}~\mathit{stmt}^*~\mathsf{dedent}
\end{array}`

Here $`s` is a simple statement, the forms before $`\mathsf{if}`, and a
statement of a block on its own lines, $`\mathit{stmt}`, is an
`if`, `while`, `for` or $`\mathit{line}`. The value after `return` or
`=` may be a tuple without parentheses, $`e, e` or $`e,` (`exprs`). The place $`p` written may be
a call, `f(x) = e` or `s.m() += e`, which writes through the reference
the call returns. A block follows
a `:`: a line of simple statements, on the same line, or an indented
sequence of statements. In a line, `;` separates simple statements and
may end it; a `;` where a statement starts, so also `;;`, is a syntax
error, as is $`\mathsf{return}~;`, since `;` cannot start the returned
value. A `;` that starts a line and stands right of the context
continues the line before; at or left of it, it is a `;` where a
statement starts, and so is one after a `;` that already ended the line
before. A `var` pattern of several names needs a value. A variable first enters scope after its declaration, also
when the next statement is on the same line. Its scope ends with the
block. A type annotation on a variable or a discard sees the same
bindings. For example, after `var List = 5`, the brackets in
`var x: List[1]` denote a subscript on that integer. Each statement
of a line is recorded at that line. `elif` is an `if` alone in the `else`
block, and an `if` sets the context of its blocks to its own column. A
string literal alone on a line is skipped, but a `;` that starts the next
line continues it. A function's docstring, a string literal alone at the
start of its body, is no statement: a `;` that starts the next line is a
`;` where a statement starts, and on the line of the `:` it is a
statement of its own, which no `;` on the next line continues. A body
that holds only the docstring, where it is no syntax error
(`docstringOnly`), is read as $`\mathsf{pass}`. A
In the body of a trait's method, the statement `...` is read as
$`\mathsf{pass}` and marks the method as a requirement. A
statement that starts with unary `-`, `+`, `~` or `not` is an expression statement
read by the full expression grammar. Otherwise, a statement that starts
with a postfix chain is an assignment when the chain is a place followed
by `=`, but the discard statement $`\_ = e` when the place is the name
`_`, an augmented assignment, read as a call of its callee (`augCallee`),
when it is followed by an augmented operator, and otherwise an expression
whose first operand is that chain. The line where each statement starts is
recorded, an `elif`'s and a simple statement's on the line of its block's
`:` included, each statement before the statements it holds. The name of a
`var` or `ref` declaration is read by `declName`, so `fn` there is the
syntax error for `fn`. A field, an element or a method of a call stays
at its position in the expression, including in the condition of an
`if` or a `while`. In `for x in e:`, the loop head holds
`e` and the body begins with the implicit declaration of `x` on the
header line. Thus `e` sees the enclosing scope and the body sees
the counter unless `x` is the discard pattern `_`.
A declaration $`\mathsf{var}~\_ = e`, with no type,
declares nothing: it is the discard statement $`\_ = e`, and so is
$`\mathsf{ref}~\_ = e`. Only the place `_` may be followed by `:` and a
type: $`\_ : \mathit{type}~(= e)^?` is the declaration named `_` that
$`\mathsf{var}~\_ : \mathit{type}~(= e)^?` also is, and declares nothing.
After any other place, a `:` is a syntax error. A slice followed by `=` or
by an augmented operator is no assignment to a place: it is read as the
expression statement that `sliceStore` makes, and the value after the
operator is read and dropped.

A `raise` takes an optional expression. A `try` block takes an `except`
block, a `finally` block or both in that order. The `except` may name
the error before the colon. Only that block sees the binding. An
`else` can follow the handler, before any `finally`.
:::

```pins
MojoGrimoire.Parse.exprStmt 10520813088441761447

MojoGrimoire.Parse.compoundKeywords 8921904498852462353

MojoGrimoire.Parse.ownLine 68833406304415485

MojoGrimoire.Parse.atDocstring 16527382828549451081

MojoGrimoire.Parse.lineEnd 10524153563242887110

MojoGrimoire.Parse.emptyBody 14400839984932252793

MojoGrimoire.Parse.docstringOnly 6797765923486382213

MojoGrimoire.Parse.simpleStmt 10035321236421935518

MojoGrimoire.Parse.exprTail 14763429171068283712

MojoGrimoire.Parse.simpleStmts 2288837673496189479

MojoGrimoire.Parse.stmt 11342049377584002433

MojoGrimoire.Parse.ifRest 4805102785211023483

MojoGrimoire.Parse.block 17001791486608355927


MojoGrimoire.Parse.stmts 13889872791721044704

MojoGrimoire.Parse.exprs 5617260248451099065

MojoGrimoire.Parse.exprsRest 13638237243718600602

MojoGrimoire.Parse.namePattern 13487763638094009021

MojoGrimoire.Parse.namedParts 15311292998264952708

MojoGrimoire.Parse.patternRest 1637500465296198728

MojoGrimoire.Parse.markParts 13497884582321676388


MojoGrimoire.Parse.boundIn 6405979686010381129
```
