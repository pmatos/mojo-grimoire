import VersoManual
import MojoGrimoire.Parse.Stmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Stmt`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Statements and declarations: readable blocks" =>

:::moduleDocs
:::

The syntax of statements, blocks, functions, structs and programs.

A block follows a `:`: either simple statements on the same line, or
statements on the lines after it, indented further. Simple statements
share a line when `;` separates them, and a `;` may end the line. A `;`
where a statement starts, `;;` and `return;` are syntax errors, and so is
a compound statement after a `;` or on the line of a block's `:`. `elif` is an `if` in
the `else` block. `print(…)` is a statement of its own, and `x += e`,
`x -= e` and `x *= e` are calls of the callees `+=`, `-=` and `*=` with
`x` and `e`, which inference replaces: by `x.__iadd__(e)` when `x` is a
struct, and otherwise by `x = x + e`, `x = x - e` or `x = x * e`.
No name of a program is such a callee. `_ = e` is the statement
`discard e`, and so is `var _ = e`, which declares nothing, so that a
read of `_` after either is `unknownVariable`. `ref _ = e` is the same
statement. The typed discard `_: T = e`, also written `var _: T = e`, and
`_: T` and `var _: T` are declarations named `_`, which declare nothing
either; `var _` alone is a read of `_`. A function, a struct or a field
may still be named `_`. An expression beginning with unary `-` or `not` is also an
expression statement. `break` and `continue` are calls
of callees of their names too (`loopExits`). A string literal on a line
of its own, a docstring, is skipped. The line where each statement
starts is recorded with its function, and each function with its struct
and the line of its `def`, for the check of the constructs outside the
subset (`MojoGrimoire.Parse.Subset`). A function or a method declared
with `fn`, which is no longer part of Mojo, is a syntax error.

A struct's `self` parameters may be written without a type: the struct is
their type. A struct's conformances are recorded in the order written,
and say how it is copied: `ImplicitlyCopyable` implicitly, as `TrivialRegisterPassable`, which
implies it; `Copyable` explicitly; and otherwise not at all.

:::readable MojoGrimoire.Parse.augOps MojoGrimoire.Parse.augCallee MojoGrimoire.Parse.exprStmt MojoGrimoire.Parse.compoundKeywords MojoGrimoire.Parse.ownLine MojoGrimoire.Parse.lineEnd
*Definition: sugar.* `p += e`, `p -= e` and `p *= e` are read as calls of
the callees `+=`, `-=` and `*=` with $`p` and $`e`, which no name of a
program is: inference replaces each with a call of the in-place method of
$`p`'s struct, or with `p = p + e`, `p = p - e` or `p = p * e`. A
call of `print` on a line of its own is the $`\mathsf{print}` statement;
any other expression there is evaluated and its value discarded.
$`\mathsf{break}` and $`\mathsf{continue}` are read as calls with no
arguments of the callees `break` and `continue`, which no
function or struct of a program has, since both are keywords. Both are outside the
subset, which the check of the constructs outside it reports. A compound
statement, one that starts with a keyword of `compoundKeywords`, must
stand on a line of its own: after a `;`, or on the line of a block's `:`,
it is a syntax error, "'if' statement must be on its own line" for `if`
(`ownLine`). A simple statement ends with the end of its line, or with a
`;` and then either the end of the line or another simple statement on
the same line (`lineEnd`).
:::

:::readable MojoGrimoire.Parse.simpleStmt MojoGrimoire.Parse.exprTail MojoGrimoire.Parse.simpleStmts MojoGrimoire.Parse.stmt MojoGrimoire.Parse.ifRest MojoGrimoire.Parse.block MojoGrimoire.Parse.stmts
*Definition: statements and blocks.*

$$`\begin{array}{lcl}
s & ::= & \mathsf{pass} \mid \mathsf{break} \mid \mathsf{continue} \mid \mathsf{return}~e^? \\
 & \mid & \mathsf{var}~x~(:\mathit{type})^?~(= e)^? \mid \mathsf{ref}~x = e \mid \_ : \mathit{type}~(= e)^? \\
 & \mid & p = e \mid p \mathrel{\mathit{op}{=}} e \mid e \\
 & \mid & \mathsf{if}~e~\mathit{block}~(\mathsf{elif}~e~\mathit{block})^*~(\mathsf{else}~\mathit{block})^? \\
 & \mid & \mathsf{while}~e~\mathit{block} \\
\mathit{line} & ::= & s~(;~s)^*~;^?~\mathsf{newline} \\
\mathit{block} & ::= & :~\mathit{line} \mid :~\mathsf{newline}~\mathsf{indent}~\mathit{stmt}^*~\mathsf{dedent}
\end{array}`

Here $`s` is a simple statement, the forms before $`\mathsf{if}`, and a
statement of a block on its own lines, $`\mathit{stmt}`, is an
$`\mathsf{if}`, a $`\mathsf{while}` or a $`\mathit{line}`. A block follows
a `:`: a line of simple statements, on the same line, or an indented
sequence of statements. In a line, `;` separates simple statements and
may end it; a `;` where a statement starts, so also `;;`, is a syntax
error, as is $`\mathsf{return}~;`, since `;` cannot start the returned
value. Each statement of a line is recorded at that line. `elif` is an `if` alone in the `else`
block. A string literal alone on a line, a docstring, is skipped. A
statement that starts with unary `-` or `not` is an expression statement
read by the full expression grammar. Otherwise, a statement that starts
with a postfix chain is an assignment when the chain is a place followed
by `=`, but the discard statement $`\_ = e` when the place is the name
`_`, an augmented assignment, read as a call of its callee (`augCallee`),
when it is followed by an augmented operator, and otherwise an expression
whose first operand is that chain. The line where each statement starts is
recorded, an `elif`'s and a simple statement's on the line of its block's
`:` included, each statement before the statements it holds. The name of a
`var` or `ref` declaration is read by `declName`, so `fn` there is the
syntax error for `fn`. A declaration $`\mathsf{var}~\_ = e`, with no type,
declares nothing: it is the discard statement $`\_ = e`, and so is
$`\mathsf{ref}~\_ = e`. Only the place `_` may be followed by `:` and a
type: $`\_ : \mathit{type}~(= e)^?` is the declaration named `_` that
$`\mathsf{var}~\_ : \mathit{type}~(= e)^?` also is, and declares nothing.
After any other place, a `:` is a syntax error.
:::

:::readable MojoGrimoire.Parse.conv MojoGrimoire.Parse.params MojoGrimoire.Parse.originNames MojoGrimoire.Parse.funDecl
*Definition: functions.*

$$`\begin{array}{lcl}
\mathit{fun} & ::= & \mathsf{def}~f(\mathit{param}^*)~\mathsf{raises}^?~(\to \mathit{result})^?~\mathit{block} \\
\mathit{param} & ::= & \mathit{conv}^?~x~(:\mathit{type})^? \\
\mathit{conv} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{var} \mid \mathsf{ref} \mid \mathsf{out} \mid \mathsf{deinit} \\
\mathit{result} & ::= & \mathit{type} \mid \mathsf{ref}~[x^+]~\mathit{type}
\end{array}`

`imm` is $`\mathsf{read}`, as is a parameter without a convention, and
`var` is $`\mathsf{owned}`. `read` where a parameter
starts is a syntax error, "`read` was removed; use `imm`", `imm` must be
followed by the parameter's name, a parameter's name is not `_`, and
`owned` is a name, not a convention: `owned xs: T` lacks a type. A parameter
must have a type, except `self` in
a method, whose type is its struct. A function without a result returns
$`\mathsf{None}`. `raises` is read and ignored: the subset raises no
errors. A result `ref [a, b] T` is a reference with the origins of the
parameters named; it names at least one. A method's name may be a
keyword, `None` or `__is_run_in_comptime_interpreter` (`memberName`), and
a function's, like a parameter's, may be none of them (`bindingName`). Each function is
recorded with the lines where the statements of its body start, and with
the struct it belongs to and the line of its `def`, for the check of
overloads.
:::

:::readable MojoGrimoire.Parse.conformances MojoGrimoire.Parse.PState.deinitScope MojoGrimoire.Parse.memberEnd MojoGrimoire.Parse.members MojoGrimoire.Parse.structDecl
*Definition: structs.*

$$`\begin{array}{lcl}
\mathit{struct} & ::= & (@\mathsf{fieldwise\_init})^?~\mathsf{struct}~S~((\mathit{name}^+))^?:~\mathit{member}^* \\
\mathit{member} & ::= & \mathit{field}~(;~\mathit{field})^*~;^?~\mathsf{newline} \mid \mathit{fun} \mid \mathit{string} \\
\mathit{field} & ::= & \mathsf{var}~x:\mathit{type} \mid \mathsf{pass}
\end{array}`

Neither a struct nor a field may be named `None` or
`__is_run_in_comptime_interpreter` (`bindingName`). A struct's
conformances are recorded in the order written. They say how
its values are copied: `ImplicitlyCopyable` implicitly, and so `TrivialRegisterPassable`, which implies it;
`Copyable` explicitly; and otherwise not at all. `TrivialRegisterPassable`
also makes the struct's values used by value. Other conformances, such
as `Movable`, are recorded and otherwise ignored. Parentheses after
the name hold at least one conformance. The method `__init__` is the
initializer, the last one declared, with the ones before it kept apart,
and the bodies of `__deinit__` and of `__del__`, the destructor's older
name, are the destructor's; every other function is a method. The
destructor's declarations are recorded in source order, and the last
one's body is the destructor's. The destructor is recorded with `self`
alone as its parameter (`deinitScope`), the scope in which validation
checks it.
The syntax also gives the order of the members in the source: each field
and each method where it stands, and a second `__init__`, or the last of
a struct's destructors, where it stands; a second destructor is a
redefinition. A member declared with `fn`
is a syntax error (`fnRemoved`). Fields and `pass` share a line when `;`
separates them, and a `;` may end it (`memberEnd`); a method after a `;`
is a syntax error, and so are a string literal and any other expression
on such a line. A string literal is a docstring only alone on its line;
followed by anything, `;` included, it is a syntax error.
:::

:::readable MojoGrimoire.Parse.addStruct MojoGrimoire.Parse.addFun MojoGrimoire.Parse.decls MojoGrimoire.Parse.parseLines MojoGrimoire.Parse.parseRaw
*Definition: programs.* A program is a sequence of structs and functions,
in any order, which the program's order of declarations records, each
struct with the order of its members. The only decorator is
`@fieldwise_init`. A function declared with `fn` is a syntax error
(`fnRemoved`), after the decorator too. `parseLines` also gives every function, method,
initializer and destructor in the order of the file, with the lines of its
statements, and each declaration, a replaced `__init__` or `__deinit__`
included, with its struct and the line of its `def`. The builtin type names
that the program's structs take are bound to them as it is read
(`bindBuiltinNames`).
:::

```pins
MojoGrimoire.Parse.augOps 6447526159147855332

MojoGrimoire.Parse.augCallee 12094097229775910933

MojoGrimoire.Parse.exprStmt 7115006509255472202

MojoGrimoire.Parse.compoundKeywords 8921904498852462353

MojoGrimoire.Parse.ownLine 12583501816145083062

MojoGrimoire.Parse.lineEnd 8926954436586196360

MojoGrimoire.Parse.simpleStmt 7839058027330554913

MojoGrimoire.Parse.exprTail 16504749970875177692

MojoGrimoire.Parse.simpleStmts 15306305050328360088

MojoGrimoire.Parse.stmt 16001710846747203782

MojoGrimoire.Parse.ifRest 5170045111129149800

MojoGrimoire.Parse.block 8321439088403954712

MojoGrimoire.Parse.stmts 15204516464221326763

MojoGrimoire.Parse.conv 1004141425779477717

MojoGrimoire.Parse.params 6468192424370219394

MojoGrimoire.Parse.originNames 4618460948220783121

MojoGrimoire.Parse.funDecl 2949808435306415748

MojoGrimoire.Parse.conformances 2962242754317640471

MojoGrimoire.Parse.PState.deinitScope 9659931752313621713

MojoGrimoire.Parse.memberEnd 10227675942626240118

MojoGrimoire.Parse.members 10601175074929437224

MojoGrimoire.Parse.structDecl 13988495209405896404

MojoGrimoire.Parse.addStruct 1547940709712580163

MojoGrimoire.Parse.addFun 7896299472636129246

MojoGrimoire.Parse.decls 6988410408260135465

MojoGrimoire.Parse.parseLines 13673098709760676241

MojoGrimoire.Parse.parseRaw 18278574751963141852
```
