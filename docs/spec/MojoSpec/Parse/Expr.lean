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
expression when it is an number or a string literal, one of the symbols
`+`, `-`, `~`, `*`, `(`, `[` and `==`, or a name that is not one of Mojo's
keywords `and`, `as`, `assert`, `break`, `case`, `class`,
`continue`, `del`, `elif`, `else`, `except`, `finally`, `for`, `from`,
`global`, `if`, `import`, `in`, `is`, `match`, `nonlocal`, `or`, `pass`,
`raise`, `return`, `struct`, `trait`, `try`, `while`, `with`, `yield`,
`__extension`, `__mlir_region`, `__match` and `__enum`. The end of a logical line, a change of indentation and a
`;` that starts a line start no expression.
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
comment and a line break between the literals inside the parentheses.
A comma separates arguments, so `print("a", "b")` prints `a b`. A
docstring must be a single token.
:::

:::readable MojoGrimoire.Parse.indexWord MojoGrimoire.Parse.indexPrefix MojoGrimoire.Parse.indexSpelling MojoGrimoire.Parse.scalarIndex MojoGrimoire.Parse.collectionArgument MojoGrimoire.Parse.indexWithSelf MojoGrimoire.Parse.writtenIndex (pin := MojoGrimoire.Parse.annotation) (pin := MojoGrimoire.Parse.ty)
*Definition: indices in annotations.* Where a local value hides
`List` or `Array`, a scalar expression can stand in the position
normally occupied by a type argument. Its operands are integer and
Boolean literals and names. Parentheses, negation, addition,
subtraction, multiplication, floor division and remainder have
their ordinary precedence. A bare name can still denote a type.
With both names bound to integers, the inner `Array` in
`List[Array]` is the integer variable. Within a struct, `Self`
in an index designates that struct.
A value index may occur inside another subscript, as in
`Array[List[(i + 1) * 2], 1]`.
:::

:::readable MojoGrimoire.Parse.collectionApplication
*Definition: a collection name used as a variable.* A local `List` or
`Array` is a variable wherever a value is expected. Its brackets are a
subscript. In `List[i]` with a local `i`, the index is that value.
Likewise `List[1]` and `List[i + 1]` take ordinary value indices,
including on the left of an assignment. In `List[i](a)` the call
applies to the result of that subscript.
A type as an index, the pair in `Array[T, n]`, and the callee in
`List[T](…)` are resolved with the receiver's type. A further index or assignment
still applies to the result of that subscript.
:::

:::readable MojoGrimoire.Parse.expr MojoGrimoire.Parse.condRest MojoGrimoire.Parse.orRest MojoGrimoire.Parse.andExpr MojoGrimoire.Parse.andRest MojoGrimoire.Parse.notExpr MojoGrimoire.Parse.arith MojoGrimoire.Parse.arithRest MojoGrimoire.Parse.unaryExpr MojoGrimoire.Parse.powRest MojoGrimoire.Parse.chain MojoGrimoire.Parse.argList MojoGrimoire.Parse.sliceBound MojoGrimoire.Parse.trailers MojoGrimoire.Parse.primary MojoGrimoire.Parse.exprList MojoGrimoire.Parse.annotation (pin := MojoGrimoire.Parse.binaryLevels)
*Definition: expressions.*

$$`\begin{array}{lcl}
e & ::= & e~\mathsf{if}~e~\mathsf{else}~e \\
 & \mid & e~\mathsf{or}~e \mid e~\mathsf{and}~e \mid \mathsf{not}~e \\
 & \mid & e \mathbin{\mathit{cmp}} e \mid e~\mathsf{is}~e \mid e~\mathsf{is}~\mathsf{not}~e \\
 & \mid & e \mathbin{|} e \mid e \mathbin{\hat{}} e \mid e \mathbin{\&} e \mid e \ll e \mid e \gg e \\
 & \mid & e + e \mid e - e \mid e * e \mid e~/~e \mid e~/\!/~e \mid e \mathbin{\%} e \\
 & \mid & -e \mid +e \mid \sim e \mid e \mathbin{*\!*} e \\
 & \mid & p \mid p\,\hat{} \mid p.\mathsf{copy}() \mid p.m(e^*) \mid f(e^*) \mid f[e, e^+](e^*) \\
 & \mid & n \mid c \times 10^{p} \mid \mathit{string} \mid \mathsf{True} \mid \mathsf{False} \mid (e) \\
 & \mid & [e^*] \mid \mathsf{List}[\mathit{type}](e^*) \\
 & \mid & () \mid (e,) \mid (e, e^+) \mid \mathsf{Tuple}[\mathit{type}^*](e^*) \\
 & \mid & \mathsf{Optional}[\mathit{type}](e^*) \mid p[\,] \\
 & \mid & p[e^? : e^?] \mid p[e^? : e^? : e^?] \\
p & ::= & x \mid p.f \mid p[e] \mid p\,\hat{}.f
\end{array}`

An argument $`e` of a call may be given by keyword, $`x=e` (`argList`). The
rows run from the loosest operators to the tightest, and the operators of
`binaryLevels` within them from the loosest level. `or`, `and` and the
operators of those levels associate to the left, and a conditional to
the right: `a if c else b if d else e` is `a if c else (b if d else e)`. A
comparison, `is` and `is not` among them, is not chained, and `not` takes a comparison or another `not`.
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
just `7`, and `()` is the empty tuple. A comma may follow the last element.
`Span(e)` makes a view of the list, the array or the view $`e`.
:::

```pins
MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 1602069643214963306

MojoGrimoire.Parse.nonOperandKeywords 7321819735596380591

MojoGrimoire.Parse.startsOperand 1738853244409358206

MojoGrimoire.Parse.stringRest 10019801285335302835

MojoGrimoire.Parse.expr 8308104295422629246

MojoGrimoire.Parse.orRest 13108786146660171436

MojoGrimoire.Parse.andExpr 2884178182915123230

MojoGrimoire.Parse.andRest 16288159519792880672

MojoGrimoire.Parse.notExpr 786849442790099079

MojoGrimoire.Parse.unaryExpr 6932237561175747702

MojoGrimoire.Parse.chain 9622568664248983754

MojoGrimoire.Parse.trailers 7750377549435957439

MojoGrimoire.Parse.primary 13529147659843616559


MojoGrimoire.Parse.exprList 8653207499783105768

MojoGrimoire.Parse.sliceBound 6354453140167829346

MojoGrimoire.Parse.Term.asPlace 18039537431953373862

MojoGrimoire.Parse.annotation 8346892147807966860

MojoGrimoire.Parse.ty 1797723756214888821


MojoGrimoire.Parse.collectionApplication 16415752793452872058

MojoGrimoire.Parse.atListField 520547771868577349

MojoGrimoire.Parse.indexWord 10260464015846497986

MojoGrimoire.Parse.indexPrefix 17518326589711628852

MojoGrimoire.Parse.indexSpelling 8265396238364557984

MojoGrimoire.Parse.scalarIndex 11567165398637759224

MojoGrimoire.Parse.collectionArgument 1747841102488133407

MojoGrimoire.Parse.indexWithSelf 11001649877861588838

MojoGrimoire.Parse.writtenIndex 279753113013874409


MojoGrimoire.Parse.arith 6809656276786568183

MojoGrimoire.Parse.arithRest 12598633898049143815

MojoGrimoire.Parse.powRest 16024551625575913438

MojoGrimoire.Parse.binaryLevels 5740250444058543272

MojoGrimoire.Parse.argList 7888491062033784983

MojoGrimoire.Parse.condRest 5483287896634000520
```
