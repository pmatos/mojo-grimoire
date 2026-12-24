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

:::readable MojoGrimoire.Parse.simpleStmt MojoGrimoire.Parse.exprTail MojoGrimoire.Parse.patternRest MojoGrimoire.Parse.simpleStmts MojoGrimoire.Parse.stmt MojoGrimoire.Parse.loopElse MojoGrimoire.Parse.ifRest MojoGrimoire.Parse.condition MojoGrimoire.Parse.matchRest MojoGrimoire.Parse.matchCases MojoGrimoire.Parse.guardRest MojoGrimoire.Parse.withRest MojoGrimoire.Parse.withTarget MojoGrimoire.Parse.block MojoGrimoire.Parse.stmts
*Definition: statements and blocks.*

$$`\begin{array}{lcl}
s & ::= & \mathsf{pass} \mid \mathsf{break} \mid \mathsf{continue} \mid \mathsf{return}~e^? \\
 & \mid & \mathsf{var}~\mathit{pattern}~(:\mathit{type})^?~(= e)^? \mid \mathsf{ref}~\mathit{pattern}~(:\mathit{type})^? = e \mid \_ : \mathit{type}~(= e)^? \\
 & \mid & p = e \mid p, \ldots, p = e \mid p \mathrel{\mathit{op}{=}} e \mid e \\
 & \mid & \mathsf{raise}~e^? \mid \mathsf{assert}~e~(,~e)^? \mid \mathsf{...} \\
 & \mid & \mathsf{comptime}~x~(:\mathit{type})^? = e \mid \mathsf{comptime~assert}~e~(,~e)^? \\
 & \mid & \mathsf{if}~e~\mathit{block}~(\mathsf{elif}~e~\mathit{block})^*~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{while}~e~\mathit{block}~(\mathsf{else}~\mathit{block})^? \mid \mathit{nested} \\
 & \mid & \mathsf{match}~e :~\mathsf{newline}~\mathit{case}^+ \mid \mathsf{guard}~e~\mathsf{else}~\mathit{block} \\
 & \mid & \mathsf{for}~(\mathsf{var} \mid \mathsf{ref})^?~\mathit{pattern}~\mathsf{in}~e~\mathit{block}~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{for}~p~\mathsf{in}~e~\mathit{block}~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{comptime~if}~e~\mathit{block}~(\mathsf{elif}~e~\mathit{block})^*~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{comptime~for}~\mathit{pattern}~\mathsf{in}~e~\mathit{block} \\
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
the call returns. A block follows
a `:`: a line of simple statements, on the same line, or an indented
sequence of statements. In a line, `;` separates simple statements and
may end it; a `;` where a statement starts, so also `;;`, is a syntax
error, as is $`\mathsf{return}~;` on one line, since `;` cannot start the
returned value. After a `return` with no value, a `;` may start the next line. A block
is empty only where the file ends, and an empty one anywhere else is a syntax
error on the line of its `:`. A `var` pattern of several names needs a value. The body of a function knows `*xs` as `xs`. A variable first enters scope after its declaration, also
when the next statement is on the same line. Its scope ends with the
block. A type annotation on a variable or a discard sees the same
bindings. For example, after `var List = 5`, the brackets in
`var x: List[1]` denote a subscript on that integer. Each statement
of a line is recorded at that line. `elif` is an `if` alone in the `else`
block. A string literal alone on a line is skipped, but a `;` that starts the next
line continues it. A function's docstring, a string literal alone at the
start of its body, is no statement, and no `;` on the next line continues it. On
the line of the `:` it is a statement of its own. A body
that holds only the docstring, where it is no syntax error
(`docstringOnly`), is read as $`\mathsf{pass}`. The
statement `...` is read as $`\mathsf{pass}`, and in the body of a trait's
method it marks the method as a requirement. Only a single name bound by `ref`
may have a type. A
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
the counter unless `x` is the discard pattern `_`. In `for p in e:`, where `p`
is a field or an element, each round first assigns the next value to that
place, which keeps the last one after the loop. A place that a call finds is
outside this definition there. An `else` after the body of a loop is a block of
the loop's own, which sees none of the names of the body.
A declaration $`\mathsf{var}~\_ = e`, with no type,
declares nothing: it is the discard statement $`\_ = e`, and so is
$`\mathsf{ref}~\_ = e`. Only the place `_` may be followed by `:` and a
type: $`\_ : \mathit{type}~(= e)^?` is the declaration named `_` that
$`\mathsf{var}~\_ : \mathit{type}~(= e)^?` also is, and declares nothing.
After any other place, a `:` is a syntax error.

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
name declares a constant, which is described with the constants of a file.
:::

```pins
MojoGrimoire.Parse.block 15126637836297061548

MojoGrimoire.Parse.simpleStmt 3031041984708648126

MojoGrimoire.Parse.exprTail 5547303874886648305

MojoGrimoire.Parse.patternRest 16388169622100272096

MojoGrimoire.Parse.simpleStmts 4886519076748254491

MojoGrimoire.Parse.stmt 16704752055957138187

MojoGrimoire.Parse.ifRest 12985681914934364457

MojoGrimoire.Parse.withRest 16013317879976728832

MojoGrimoire.Parse.withTarget 14771965273433007421

MojoGrimoire.Parse.loopElse 9093201280918117381

MojoGrimoire.Parse.stmts 6823830832748999153

MojoGrimoire.Parse.condition 13314631735035448484

MojoGrimoire.Parse.matchRest 6745490528970366584

MojoGrimoire.Parse.matchCases 4280872141688784528

MojoGrimoire.Parse.guardRest 16691738756304893301
```
