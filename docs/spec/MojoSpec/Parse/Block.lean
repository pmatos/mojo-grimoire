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
a compound statement after a `;` or on the line of a block's `:`. The section
on layout says when a `;` may start the next line. `elif` is an `if` in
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

:::readable MojoGrimoire.Parse.simpleStmt MojoGrimoire.Parse.simpleStmts MojoGrimoire.Parse.stmt MojoGrimoire.Parse.loopElse MojoGrimoire.Parse.ifRest MojoGrimoire.Parse.condition MojoGrimoire.Parse.matchRest MojoGrimoire.Parse.matchCases MojoGrimoire.Parse.guardRest MojoGrimoire.Parse.withRest MojoGrimoire.Parse.withTarget MojoGrimoire.Parse.block MojoGrimoire.Parse.stmts
*Definition: statements and blocks.*

$$`\begin{array}{lcl}
s & ::= & \mathsf{pass} \mid \mathsf{break} \mid \mathsf{continue} \mid \mathsf{return}~e^? \\
 & \mid & \mathit{assignment} \\
 & \mid & \mathsf{raise}~e^? \mid \mathsf{assert}~e~(,~e)^? \mid \mathsf{...} \\
 & \mid & \mathsf{comptime}~x~(:\mathit{type})^? = e \mid \mathsf{comptime~assert}~e~(,~e)^? \\
 & \mid & \mathsf{if}~e~\mathit{block}~(\mathsf{elif}~e~\mathit{block})^*~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{while}~e~\mathit{block}~(\mathsf{else}~\mathit{block})^? \mid \mathit{decorator}^*~\mathit{nested} \\
 & \mid & \mathsf{match}~e :~\mathsf{newline}~\mathit{case}^+ \mid \mathsf{guard}~e~\mathsf{else}~\mathit{block} \\
 & \mid & \mathsf{for}~(\mathsf{var} \mid \mathsf{ref})^?~\mathit{pattern}~\mathsf{in}~e~\mathit{block}~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{for}~p~\mathsf{in}~e~\mathit{block}~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{comptime~if}~e~\mathit{block}~(\mathsf{elif}~e~\mathit{block})^*~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{comptime~for}~x~\mathsf{in}~e~\mathit{block}~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{comptime~match}~e :~\mathsf{newline}~\mathit{case}^+ \mid \mathsf{comptime~guard}~e~\mathsf{else}~\mathit{block} \\
 & \mid & \mathsf{try}~\mathit{block}~(\mathit{except}^+~(\mathsf{else}~\mathit{block})^?)^?~(\mathsf{finally}~\mathit{block})^? \\
 & \mid & \mathsf{with}~\mathit{item}~(,~\mathit{item})^*~\mathit{block} \\
\mathit{except} & ::= & \mathsf{except}~(\mathit{type}~(\mathsf{as}~x)^? \mid \mathsf{as}~x \mid x)^?~\mathit{block} \\
\mathit{item} & ::= & e~(\mathsf{as}~(\mathsf{var} \mid \mathsf{ref})^?~\mathit{target})^? \\
\mathit{case} & ::= & \mathsf{case}~\mathit{pattern}~(\mathsf{if}~e)^?~\mathit{block} \\
\mathit{line} & ::= & s~(;~s)^*~;^?~\mathsf{newline} \\
\mathit{block} & ::= & :~\mathit{line} \mid :~\mathsf{newline}~\mathsf{indent}~\mathit{stmt}^*~\mathsf{dedent}
\end{array}`

Here $`s` is a simple statement, the forms before $`\mathsf{if}`, and a
statement of a block on its own lines, $`\mathit{stmt}`, is one of the
forms from $`\mathsf{if}` on or a $`\mathit{line}`. The value after `return` or
`=` may be a tuple without parentheses, $`e, e` or $`e,` (`exprs`). The place $`p` written may be
a call, `f(x) = e` or `s.m() += e`, which writes through the reference
the call returns. The decorators of a function in a block stand on lines of their own before its
$`\mathsf{def}`. Before $`\mathsf{pass}` or $`\mathsf{...}` they mean nothing. A block follows
a `:`: a line of simple statements, on the same line, or an indented
sequence of statements. In a line, `;` separates simple statements and
may end it; a `;` where a statement starts, so also `;;`, is a syntax
error, as is $`\mathsf{return}~;` on one line, since `;` cannot start the
returned value. After a `return` with no value, a `;` may start the next line. A block
is empty only where the file ends, and an empty one anywhere else is a syntax
error on the line of its `:`. A `var` pattern of several names needs a value. In a block only a `def` has decorators, each on a line before it. The body of a function knows `*xs` as `xs`. A variable first enters scope after its declaration, also
when the next statement is on the same line. Its scope ends with the
block. A type annotation on a variable or a discard sees the same
bindings. For example, after `var List = 5`, the brackets in
`var x: List[1]` denote a subscript on that integer. Each statement
of a line is recorded at that line. `elif` is an `if` alone in the `else`
block, and an `if` written alone in a block after `else:` gets a
$`\mathsf{pass}` after it (`elseBlock`). A string literal alone on a line is skipped, but a `;` that starts the next
line continues it. A function's docstring, a string literal alone at the
start of its body, is no statement, and no `;` on the next line continues it. On
the line of the `:` it is a statement of its own. A body
that holds only the docstring, where it is no syntax error
(`docstringOnly`), is read as $`\mathsf{pass}`. The
statement `...` is read as $`\mathsf{pass}`, and in the body of a trait's
method it marks the method as a requirement. Any other simple
statement is an assignment, which the section before describes. A target `_` makes it
the discard statement $`\_ = e`, and an augmented operator a call of its
callee (`augCallee`). The line where each statement starts is
recorded, an `elif`'s and a simple statement's on the line of its block's
`:` included, each statement before the statements it holds. The name of a
`var` or `ref` declaration is read by `declName`, so `fn` there is the
syntax error for `fn`. A field, an element or a method of a call stays
at its position in the expression, including in the condition of an
`if` or a `while`. In `for x in e:`, the loop head holds
`e` and the body begins with the implicit declaration of `x` on the
header line. Thus `e` sees the enclosing scope and the body sees
the counter unless `x` is the discard pattern `_`. `for var x in e:` declares
$`x` as a variable of its own. In `for p in e:`, where `p`
is a field or an element, each round first assigns the next value to that
place, which keeps the last one after the loop (`targetName`). A place that a call finds is
outside this definition there. An `else` after the body of a loop is a block of
the loop's own, which sees none of the names of the body.
A declaration $`\mathsf{var}~\_ = e`, with no type,
declares nothing: it is the discard statement $`\_ = e`, and so is
$`\mathsf{ref}~\_ = e`. The declaration named `_` that
$`\_ : \mathit{type}~(= e)^?` and $`\mathsf{var}~\_ : \mathit{type}~(= e)^?`
make declares nothing either.

A `raise` takes an optional expression. A `try` block takes `except`
blocks, a `finally` block or both in that order. An `except` may name a type of
error, and the error after `as`. A single name is the type when a struct of the
file or of the library has it and no variable hides it, and otherwise names the
error. So `except String:` takes a `String`, but `except Int:` takes every error
and calls it `Int`, which is only another name for a type. Only that
block sees the binding. An `else` can follow the handlers, before any `finally`.

After `if`, `elif`, `while` and `guard` may stand `case p = e` in place of a
condition. The cases of a `match` are indented, or stand at the column of the
`match`, and nothing else stands between them. The names of a pattern are
declared at the start of the block of its case, before the `if` clause, and
those of a `guard case` after the `guard`.

A $`\mathit{target}` is a name, names in parentheses, or, with neither
`var` nor `ref`, an expression that names a place. It has no type: in
`with M as x: Int`, the body is the statement `Int`. No comma may follow the
last item.

`comptime` before an `if` or a `for` makes it one of compile time, and each
`elif` of such an `if` is one too. The word `comptime` is not repeated there.
`comptime assert` takes a claim and may take a message. `comptime` before a
name declares a constant, which is described with the constants of a file. Each
of these may also stand within a line, `if c: comptime if d: f()`, where no other
statement with a block may. An `else` on the next line belongs to the statement that
starts the line.
:::

```pins
MojoGrimoire.Parse.block 17755799529590256175

MojoGrimoire.Parse.simpleStmt 1210785584711593531

MojoGrimoire.Parse.simpleStmts 17134522986393169589

MojoGrimoire.Parse.stmt 12315618882184456510

MojoGrimoire.Parse.ifRest 16605302224698217248

MojoGrimoire.Parse.withRest 16013317879976728832

MojoGrimoire.Parse.withTarget 5427270807018941857

MojoGrimoire.Parse.loopElse 9093201280918117381

MojoGrimoire.Parse.stmts 6823830832748999153

MojoGrimoire.Parse.condition 13314631735035448484

MojoGrimoire.Parse.matchRest 6745490528970366584

MojoGrimoire.Parse.matchCases 17555719849873867168

MojoGrimoire.Parse.guardRest 13964784329083315891
```
