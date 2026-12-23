import VersoManual
import MojoGrimoire.Parse.Expr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Expr`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Expressions: readable blocks" =>

:::moduleDocs
:::

The syntax of expressions, with Mojo's precedence, loosest first:
`if` … `else`, `or`, `and`, `not`, comparisons, `|`, `^`, `&`, the shifts, `+` and `-`, `*`, `/`,
`//` and `%`, unary `-`, `+` and `~`, `**`,
and then the postfix forms of a primary expression.

A postfix chain starts from a primary expression. From a name, it stays a
place while it reads fields and indices; `x^`, `x.copy()`, a method call
`x.m(…)` and a call `f(…)` make it an expression. `x^` followed by `.`
stays a place, `transferred x`, whose fields and methods the chain goes on
to read: `x^.f` is the field `f` of `x`, which it borrows, and
`x^.m(…)` a call on `x` that takes it only for a method whose `self` is
`var`. The type of a literal `[…]` is left for
inference, and `List[T]()` is an empty list of `T`, where `T` is a type
argument (`typeArgument`), so `List[None]` is not a list of `None`. `List[T](e₁, …, eₙ)`
with arguments is a call of `List`'s initializer, which is valid only
for one argument, a list or an array of `T` that it copies, or an
integer range when `T` is `Int`. Other iterables are outside the subset.

`List.a` written without `[…]` is a field of the name `List` when the type
lacks `a`, and when `a` is a member of `List` that is assigned to. The other
uses of the prelude type without `[…]` are syntax errors. A local variable
named `List` follows the ordinary rules for variables.

`^` is also binary XOR. `^` after a term is XOR when the next token of the logical line can start
an expression and is not `.`, and a transfer otherwise.

:::readable MojoGrimoire.Parse.Term MojoGrimoire.Parse.Term.toExpr
*Definition: terms.* A postfix chain is a place when it reads fields
or indices of a name or of a call that returns a reference. A
place used where an expression is expected is read as a value.
:::

:::readable MojoGrimoire.Parse.Term.asPlace
*Definition: the place a postfix form reads.* A field, an index or a
transfer reads from a place. After a call or a quoted literal, it reads
from the location that the value names, and so does a field or a method
after an operator expression in parentheses. Any other value has none,
and the program is outside the subset.
:::

:::readable MojoGrimoire.Parse.nonOperandKeywords MojoGrimoire.Parse.startsOperand
*Definition: tokens that start an operand.* A token can start an
expression when it is a number or a string literal, one of the symbols
`+`, `-`, `~`, `*`, `(`, `[`, `{` and `==`, or a name that is not one of Mojo's
keywords `and`, `as`, `assert`, `break`, `case`, `class`,
`continue`, `del`, `elif`, `else`, `except`, `finally`, `for`, `from`,
`global`, `if`, `import`, `in`, `is`, `match`, `nonlocal`, `or`, `pass`,
`raise`, `return`, `struct`, `trait`, `try`, `while`, `with`, `yield`,
`__extension`, `__mlir_region`, `__match` and `__enum`. The end of a line, and the start or the end of a block, start no expression.
:::

:::readable MojoGrimoire.Parse.atListField
*Definition: a field of `List`.* After the prelude name `List`, a field is next when
`.` and a name $`a` follow, and either `List` has no attribute $`a`, or $`a`
is a member of `List` that `=` or an augmented assignment follows.
:::

:::readable MojoGrimoire.Parse.stringRest
*Definition: adjacent string literals.* In an expression, a run of string
literal tokens forms one string. Join their decoded text in order with
no separator. For example, `print("a" 'b')` prints `ab`, even with a
comment and a line break between the literals inside the parentheses. An
error after the run is on the line of its last literal.
A comma separates arguments, so `print("a", "b")` prints `a b`. A
docstring must be a single token.
:::

:::readable MojoGrimoire.Parse.indexWithSelf MojoGrimoire.Parse.writtenIndex
*Definition: the index in an annotation.* An index that stands where a type
argument is expected is read as an expression from the text that the
annotation keeps. Within a struct, `Self` there designates that struct.
:::

:::readable MojoGrimoire.Parse.appliedCallee
*Rule: brackets after a member.* The brackets in $`p.m[\mathit{args}](e^*)` hold
arguments of the method $`m` where the arguments read as such. When no call follows,
as in $`p.m[i, j]`, they hold the indices of an element of the field $`m`.
:::

:::readable MojoGrimoire.Parse.expr MojoGrimoire.Parse.condRest MojoGrimoire.Parse.orRest MojoGrimoire.Parse.andExpr MojoGrimoire.Parse.andRest MojoGrimoire.Parse.notExpr MojoGrimoire.Parse.comparand MojoGrimoire.Parse.compareRest MojoGrimoire.Parse.chainLinks MojoGrimoire.Parse.arith MojoGrimoire.Parse.arithRest MojoGrimoire.Parse.unaryExpr MojoGrimoire.Parse.powRest MojoGrimoire.Parse.chain MojoGrimoire.Parse.argList MojoGrimoire.Parse.sliceBound MojoGrimoire.Parse.trailers MojoGrimoire.Parse.primary MojoGrimoire.Parse.exprList MojoGrimoire.Parse.annotation (pin := MojoGrimoire.Parse.binaryLevels) MojoGrimoire.Parse.braces
*Definition: expressions.*

$$`\begin{array}{lcl}
e & ::= & e~\mathsf{if}~e~\mathsf{else}~e \\
 & \mid & e~\mathsf{or}~e \mid e~\mathsf{and}~e \mid \mathsf{not}~e \\
 & \mid & e~(\mathit{cmp}~e)^+ \qquad \mathit{cmp} ::= {<} \mid {\le} \mid {>} \mid {\ge} \mid {==} \mid {\ne} \mid \mathsf{is} \mid \mathsf{is}~\mathsf{not} \\
 & \mid & e \mathbin{|} e \mid e \mathbin{\hat{}} e \mid e \mathbin{\&} e \mid e \ll e \mid e \gg e \\
 & \mid & e + e \mid e - e \mid e * e \mid e~/~e \mid e~/\!/~e \mid e \mathbin{\%} e \\
 & \mid & -e \mid +e \mid \sim e \mid e \mathbin{*\!*} e \\
 & \mid & p \mid p\,\hat{} \mid p.\mathsf{copy}() \mid p.m(e^*) \mid f(e^*) \mid f[e, e^+](e^*) \\
 & \mid & n \mid c \times 10^{p} \mid \mathit{string} \mid \mathsf{True} \mid \mathsf{False} \mid (e) \\
 & \mid & [e^*] \mid \mathsf{List}[\mathit{type}](e^*) \\
 & \mid & () \mid (e,) \mid (e, e^+) \mid \mathsf{Tuple}[\mathit{type}^*](e^*) \\
 & \mid & \mathsf{Optional}[\mathit{type}](e^*) \mid p[\,] \\
 & \mid & \mathsf{comptime}~(e) \mid f[\mathit{arg}^*](e^*) \\
 & \mid & \{(e : e)^*\} \mid \mathsf{Dict}[\mathit{type}, \mathit{type}](e^*) \\
 & \mid & p[e^? : e^?] \mid p[e^? : e^? : e^?] \mid \mathit{lambda} \\
p & ::= & x \mid p.f \mid p[e^+] \mid p\,\hat{}.f
\end{array}`

An argument $`e` of a call may be given by keyword, $`x=e` (`argList`). A
`lambda` has the form that `lambdaRest` gives, and is looser than every
operator. The
rows run from the loosest operators to the tightest, and the operators of
`binaryLevels` within them from the loosest level. `or`, `and` and the
operators of those levels associate to the left, and a conditional to
the right: `a if c else b if d else e` is `a if c else (b if d else e)`.
Comparisons, `is` and `is not` among them, chain: `a < b < c` is no comparison of
`a < b` with `c`. `not` takes the comparisons that follow it or another `not`, also
as the right operand of a comparison: `a == not b < c` is `a == (not b < c)`. After
the first comparison of a chain `is not x` is `is (not x)`.
Unary `-`, `+` and `~` associate to the right, so `~-x` inverts `-x`. `**`
takes a postfix chain on its left and a unary expression on its right.
A negated integer literal is a negative literal. A postfix chain starts
from a primary expression: fields and indices of a place stay a place,
and `^`, `.copy()`, a method call or a call make an expression. A call
of a name, also in parentheses, names a function or a struct, and a call
of any other term, such as `xs[0](1)` or `g()(1)`, calls its value, whose
type inference gives. A name indexed by two or more expressions and
called, `g[S, R](x)`, calls the instance of a generic function at those
type arguments; with one, `g[S](x)`, it reads as the call of an indexed
value until the generic functions are known (`explicitCall`). A field, an index or `^` after a
call or a method call reads the location that the call names
(`Term.asPlace`), and so does a field or a method after an operator
expression in parentheses. `^` is a transfer only when the token after
it does not start an operand; otherwise it is binary XOR. So $`p\,\hat{}`
ends a chain, what follows it being an operator or the end of the
expression, unless `.` follows it: then it is the place $`p\,\hat{}`,
whose fields and methods the chain goes on to read, as in `p^.f` and
`p^.m(…)`. The name after `.` may be a keyword (`memberName`). `Scalar[DType.t]` and `SIMD[DType.t, 1]` name a number type
(`simdArguments`), and `x.cast[DType.t]()` converts `x` to that type. A
missing name is a syntax error on the line of the dot, even when the
next token is on a later line. `fn`,
which is no longer part of Mojo, cannot start a primary expression
(`fnRemoved`). The prelude name `List` starts a primary expression only before `[`
or before a field (`atListField`).
A `[` after a place opens an index, or a slice when a `:` follows the
first expression or stands where it would (`sliceBound` reads each part
that is written). A slice is the call that `sliceCall` makes, which is no
place.
A literal $`[e^*]` is left for inference to type, and $`\mathsf{List}[\mathit{type}]()` is an empty list literal.
Its type is a type argument, read by `typeArgument`, so $`\mathsf{List}[\mathsf{None}]` is no list of $`\mathsf{None}`.
With arguments, $`\mathsf{List}[\mathit{type}](e^+)` is its own
expression, which is valid only for one argument, a list or an array
that it copies, or an integer range when the element type is `Int`.
A comma in parentheses makes a tuple: `(7,)` has one element, `(7)` is
just `7`, and `()` is the empty tuple. Braces around pairs make a dictionary.
A comma may follow the last element or pair.
`Span(e)` makes a view of the list, the array or the view $`e`.

$`\mathsf{comptime}~(e)` is the value that $`e` has at compile time. Brackets
after a name that hold several arguments, a type, or an argument with the
name of its parameter are the arguments of a declaration with parameters
(`appliedPlace`); a single value there is an index until the declarations
are known.
:::

```pins
MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 14255258425248099652

MojoGrimoire.Parse.nonOperandKeywords 13790039920514283859

MojoGrimoire.Parse.startsOperand 13913076104536322388

MojoGrimoire.Parse.stringRest 18255458067004723072

MojoGrimoire.Parse.expr 15177541071817879316

MojoGrimoire.Parse.orRest 7078733576157587827

MojoGrimoire.Parse.andExpr 1623331955423433817

MojoGrimoire.Parse.andRest 15482247339797834089

MojoGrimoire.Parse.notExpr 7066305907765736376

MojoGrimoire.Parse.unaryExpr 11308631205448026261

MojoGrimoire.Parse.chain 18446642175696825289

MojoGrimoire.Parse.trailers 6324472550562711958

MojoGrimoire.Parse.primary 6639278487920205108


MojoGrimoire.Parse.exprList 9371572756956909137

MojoGrimoire.Parse.sliceBound 12524558909309915137

MojoGrimoire.Parse.Term.asPlace 16264334522822221062

MojoGrimoire.Parse.annotation 3754713262587861387


MojoGrimoire.Parse.atListField 15062524428773369965

MojoGrimoire.Parse.indexWithSelf 17945998974165624089

MojoGrimoire.Parse.writtenIndex 7442698545506470241


MojoGrimoire.Parse.arith 10446449266142932724

MojoGrimoire.Parse.arithRest 5212384190474034312

MojoGrimoire.Parse.powRest 4297962087386811192

MojoGrimoire.Parse.binaryLevels 2220298516056654354

MojoGrimoire.Parse.argList 7035561193437032008

MojoGrimoire.Parse.condRest 18419277342589371968

MojoGrimoire.Parse.appliedCallee 3395105416270465912

MojoGrimoire.Parse.braces 380603128862363132

MojoGrimoire.Parse.comparand 5296520794195784176

MojoGrimoire.Parse.compareRest 1853366384269718739

MojoGrimoire.Parse.chainLinks 14706334559303598642
```
