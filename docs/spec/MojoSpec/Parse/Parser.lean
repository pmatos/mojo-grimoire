import VersoManual
import MojoGrimoire.Parse.Parser
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Parser`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Names, keywords and types: readable blocks" =>

:::moduleDocs
:::

The names, keywords and types of the concrete syntax. A type that a
program leaves implicit is written $`?` here; the section on type
inference says which type it stands for.

:::readable MojoGrimoire.Parse.loopExits MojoGrimoire.Parse.reservedWords MojoGrimoire.Parse.keywords MojoGrimoire.Parse.expressionKeywords MojoGrimoire.Parse.unbindableNames MojoGrimoire.Parse.name MojoGrimoire.Parse.bindingName MojoGrimoire.Parse.memberName MojoGrimoire.Parse.fnRemoved MojoGrimoire.Parse.declName MojoGrimoire.Parse.nonDiscardName (pin := MojoGrimoire.Core.Name.keywords)
*Definition: names.* A name is an identifier token that is not a keyword:
`def`, `fn`, `struct`, `var`, `ref`, the control-flow words, the boolean
operators and literals, and the words Mojo reserves for other statements
and expressions or keeps for later (`reservedWords`), such as `class`,
`in`, `is`, `match`, `case`, `lambda`, `comptime` and `async`.
`imm`, `mut`, `out` and `deinit` are names except at the start of a
parameter, where they give its convention. There `read` is an error.
Elsewhere `read` is a name, as are `owned` and `alias`. After the
parameter list `raises` marks an effect. It can also name a parameter,
as in `def f(raises: Int) raises`. `break` and `continue`
(`loopExits`) are keywords. So a variable, a parameter, a field, a
function, a struct, a type or an operand named by a keyword is a syntax
error, at the line of the keyword, except where a type or an operand is
read: there `not`, `var`, `ref`, `async`, `await` and `comptime` start an
expression or a pattern of their own, and the error is at the token after
the keyword (`expressionKeywords`). `None` and
`__is_run_in_comptime_interpreter` are values of the prelude, and `None`
is also a type, but no declaration may bind either (`unbindableNames`,
`bindingName`): a variable, a parameter, a field, a function or a struct
of either name is a syntax error. A method's name in a struct and the
name after `.` may be any identifier, a keyword or one of these two
included (`memberName`). `fn` is no longer part of Mojo: where a
function, a method, a statement or an expression starts, and as the
name of a `var` or `ref` declaration, which then reads as an
expression, `fn` is the syntax error "`fn` has been removed; use `def`
instead" (`fnRemoved`, `declName`). A free function, a struct, a trait, a
field or a parameter cannot be named `_` (`nonDiscardName`).
:::

:::readable MojoGrimoire.Parse.ty MojoGrimoire.Parse.namedType MojoGrimoire.Parse.typeArgument MojoGrimoire.Parse.fnParams MojoGrimoire.Parse.fnConv MojoGrimoire.Parse.fnEffects MojoGrimoire.Parse.typeArgs MojoGrimoire.Parse.appliedGenerics MojoGrimoire.Parse.appliesHere MojoGrimoire.Parse.heldType MojoGrimoire.Parse.viewName? MojoGrimoire.Parse.viewMut MojoGrimoire.Parse.originPath MojoGrimoire.Parse.originPlaces MojoGrimoire.Parse.viewOrigin MojoGrimoire.Parse.importedGenerics
*Definition: types.*

$$`\begin{array}{lcl}
\mathit{type} & ::= & \mathit{num} \mid \mathsf{Bool} \mid \mathsf{None} \mid \mathsf{String} \\

 & \mid & \mathsf{List}[\mathit{type}] \mid \mathsf{Array}[\mathit{type}, n] \\
 & \mid & \mathsf{Tuple}[\mathit{type}^*] \mid \mathsf{Optional}[\mathit{type}] \mid (\mathit{type}^*) \\
 & \mid & \mathsf{Dict}[\mathit{type}, \mathit{type}] \mid \mathsf{DictEntry}[\mathit{type}, \mathit{type}] \\
 & \mid & \mathsf{Span}[\mathit{type}, \mathit{origin}] \mid n \\
 & \mid & \mathit{name} \mid \mathit{name}~\mathit{args}~(.x \mid \mathit{args})^* \\
 & \mid & \mathsf{def}(\mathit{fparam}^*)~\mathit{effects}~(\to \mathit{type})^? \\
\mathit{fparam} & ::= & \mathit{fconv}^?~(x^?:)^?~\mathit{type} \\
\mathit{fconv} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{var} \\
\mathit{effects} & ::= & \mathsf{thin} \mid \mathsf{thin}~\mathsf{raises} \mid \mathsf{raises}~\mathsf{thin} \\
\mathit{num} & ::= & \mathsf{Int} \mid \mathsf{Int8} \mid \mathsf{UInt8} \mid \cdots \\
 & \mid & \mathsf{Scalar}[\mathsf{DType}.x] \mid \mathsf{SIMD}[\mathsf{DType}.x, 1] \\
\mathit{origin} & ::= & \_ \mid \mathsf{origin\_of}(p^+) \mid x.\mathsf{origin}
\end{array}`

A number type is written by its name or through the field $`x` of `DType`
that stands for it (`MojoGrimoire.Core.NumTy`). An integer literal $`n` read as a type is a value where a type is
expected, which is rejected later (`literalTy`). A function type's
parameters are separated by commas, and a parameter
with no convention is $`\mathsf{read}`. An unnamed parameter may have
a colon before the type. The first `mut` in `def(mut: Int) thin` makes
the parameter mutable. In `def(imm mut: Int) thin`, `mut` names the
parameter. Each named parameter is in scope in later parameter types
and in the result. If a struct is called `mut`, `def(imm mut) thin` takes an
unnamed parameter of that type. A parameter cannot be named `_`, `None`
or `__is_run_in_comptime_interpreter`. A function type with no result
returns $`\mathsf{None}`. A leading `read` is a syntax error, as in a
declaration, and so are a parameter with the convention `ref`, `out` or
`deinit`, a function type with no `thin`, and an effect written twice.

The size $`n` of an array is an integer literal, or a value known at compile
time. A name with arguments in brackets is the type that a declaration with
parameters makes of them, and a name after a type is a member of it. When a local value
hides `List` or `Array`, the brackets denote a subscript on that
value, as described under expressions. A type used as an index operand
has the same spelling, `String` included. Any other name is the
name of a struct, which validation looks up. In the syntax, $`?` stands
for a type that the program leaves to inference. $`\mathsf{None}` as the
type argument of a list or an array is a value where Mojo expects a
type, which is invalid: `typeArgument` reads it as $`?`, which validation
rejects as `invalidType`. The arguments of `Tuple` are separated by
commas, and one may follow the last. `(A, B)` is read where a type is
expected, but it is a value, which is rejected later (`tupleOfTypes`).
The type of a view names the type of its elements and, after it, its origin.
`_` leaves the origin to be found, and `mut=True` or `mut=False` before the
element type says whether the view can change its elements. A place in
`origin_of` is an element, as in `origin_of(xs[0])`. A type whose values
hold views, such as a list of views, is outside the subset.
`MutSpan` and `ImmSpan` are views that say `mut=True` and `mut=False`.
:::

```pins
MojoGrimoire.Core.Name.keywords 5512139460937007926

MojoGrimoire.Parse.loopExits 13999457515259845351

MojoGrimoire.Parse.keywords 14809911561631476065

MojoGrimoire.Parse.name 12292543897708582914

MojoGrimoire.Parse.memberName 13309694864398304723

MojoGrimoire.Parse.fnRemoved 2049785970913906867

MojoGrimoire.Parse.declName 6990126213935249565

MojoGrimoire.Parse.nonDiscardName 17355516790029495183

MojoGrimoire.Parse.namedType 11020201862319995994

MojoGrimoire.Parse.ty 4330121004402276372


MojoGrimoire.Parse.typeArgument 9038783554731112051

MojoGrimoire.Parse.reservedWords 16679267944137123501

MojoGrimoire.Parse.unbindableNames 5077959854918325628

MojoGrimoire.Parse.bindingName 17561934242619284808

MojoGrimoire.Parse.expressionKeywords 3671478587881352742

MojoGrimoire.Parse.fnParams 7441559404389569740

MojoGrimoire.Parse.fnConv 6252249467066680369

MojoGrimoire.Parse.fnEffects 11281004091498224776

MojoGrimoire.Parse.typeArgs 9390011043050911691


MojoGrimoire.Parse.appliedGenerics 377501753953877943

MojoGrimoire.Parse.appliesHere 1495971226980817380

MojoGrimoire.Parse.heldType 4792731945680402919

MojoGrimoire.Parse.viewName? 15651674511094518729

MojoGrimoire.Parse.viewMut 14933646048859734808

MojoGrimoire.Parse.originPath 15535796996129065677

MojoGrimoire.Parse.originPlaces 17863842972883319846

MojoGrimoire.Parse.viewOrigin 9200309691427056101

MojoGrimoire.Parse.importedGenerics 1826368144857877117

```
