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

:::readable MojoGrimoire.Parse.loopExits MojoGrimoire.Parse.expressionKeywords MojoGrimoire.Parse.unbindableNames MojoGrimoire.Parse.name MojoGrimoire.Parse.bindingName MojoGrimoire.Parse.word MojoGrimoire.Parse.memberName MojoGrimoire.Parse.fnRemoved MojoGrimoire.Parse.declName MojoGrimoire.Parse.nonDiscardName (pin := MojoGrimoire.Parse.reservedWords) (pin := MojoGrimoire.Parse.keywords) (pin := MojoGrimoire.Core.Name.keywords)
*Definition: names.* A name is an identifier token that is not a keyword:
`def`, `fn`, `struct`, `var`, `ref`, the control-flow words, the boolean
operators and literals, and the words Mojo reserves for other statements
and expressions or keeps for later (`reservedWords`), such as `class`,
`in`, `is`, `match`, `case`, `guard`, `enum`, `union`, `lambda`, `comptime` and
`async`.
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

:::readable MojoGrimoire.Parse.ty MojoGrimoire.Parse.namedType MojoGrimoire.Parse.typeArgument MojoGrimoire.Parse.fnParams MojoGrimoire.Parse.fnDefault MojoGrimoire.Parse.fnConv MojoGrimoire.Parse.abiEffect MojoGrimoire.Parse.effects MojoGrimoire.Parse.functionTrait MojoGrimoire.Parse.typeArgs MojoGrimoire.Parse.appliedGenerics MojoGrimoire.Parse.appliesHere MojoGrimoire.Parse.heldType MojoGrimoire.Parse.viewName? MojoGrimoire.Parse.viewMut MojoGrimoire.Parse.originPath MojoGrimoire.Parse.originPlaces MojoGrimoire.Parse.viewOrigin MojoGrimoire.Parse.writtenParams
*Definition: types.*

$$`\begin{array}{lcl}
\mathit{type} & ::= & \mathit{num} \mid \mathsf{Bool} \mid \mathsf{None} \mid \mathsf{String} \\

 & \mid & \mathsf{List}[\mathit{type}] \mid \mathsf{Array}[\mathit{type}, n] \mid \mathsf{List} \mid \mathsf{Array} \\
 & \mid & \mathsf{Tuple}[\mathit{type}^*] \mid \mathsf{Optional}[\mathit{type}] \mid (\mathit{type}^*) \\
 & \mid & \mathsf{Dict}[\mathit{type}, \mathit{type}] \mid \mathsf{DictEntry}[\mathit{type}, \mathit{type}] \mid \mathsf{Set}[\mathit{type}] \\
 & \mid & \mathsf{Span}[\mathit{type}, \mathit{origin}] \mid n \\
 & \mid & \mathit{name} \mid \mathit{name}~\mathit{args}~(.x \mid \mathit{args})^* \\
 & \mid & \mathsf{type\_of}(e)~(.x \mid \mathit{args})^* \\
 & \mid & \mathsf{def}(\mathit{fparam}^*)~\mathit{effects}~(\to \mathit{type})^? \\
\mathit{fparam} & ::= & \mathit{fconv}^?~(x^?:)^?~\mathit{type}~(=~\mathit{literal})^? \mid {*} \mid {/} \\
\mathit{fconv} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{var} \\
\mathit{effects} & ::= & (\mathsf{thin} \mid \mathsf{raises} \mid \mathsf{abi}(s))^* \\
\mathit{num} & ::= & \mathsf{Int} \mid \mathsf{Int8} \mid \mathsf{UInt8} \mid \cdots \\
 & \mid & \mathsf{Scalar}[\mathsf{DType}.x] \mid \mathsf{SIMD}[\mathsf{DType}.x, e] \\
\mathit{origin} & ::= & \_ \mid \mathsf{origin\_of}(p^+) \mid x.\mathsf{origin}
\end{array}`

`List` and `Array` may stand without their parameters, or with `[_]` or
`[...]`, where the value of a variable gives them (`bareDecl`). A number type
is written by its name or through the field $`x` of `DType`
that stands for it (`MojoGrimoire.Core.NumTy`). An integer literal $`n` read as a type is a value where a type is
expected, which is rejected later (`literalTy`). A function type that is not
`thin` is a trait, not a type, and its text is its name. A function type's
parameters are separated by commas, and a parameter
with no convention is $`\mathsf{read}`. The markers `*` and `/` stand among them
as in a declaration, and a default value is an integer or a Boolean literal. An unnamed parameter may have
a colon before the type. The first `mut` in `def(mut: Int) thin` makes
the parameter mutable. In `def(imm mut: Int) thin`, `mut` names the
parameter. Each named parameter is in scope in later parameter types
and in the result. If a struct is called `mut`, `def(imm mut) thin` takes an
unnamed parameter of that type. A parameter cannot be named `_`, `None`
or `__is_run_in_comptime_interpreter`. A function type with no result
returns $`\mathsf{None}`. A leading `read` is a syntax error, as in a
declaration, and so are a parameter with the convention `ref`, `out` or
`deinit`, a function type with no `thin`, and an effect written twice. The
effects stand in any order. `abi(s)` holds a text, `"C"` or `"c"` for the
conventions of C, `"Mojo"` or `"mojo"` for those of a function that has no
`abi`. The conventions of C exclude `raises`, a syntax error. Any other text
is rejected later (`abiError`). A text that is not a literal is outside the
subset.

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
hold views, such as an optional view, is outside the subset, except a list of views
of a text.
`MutSpan` and `ImmSpan` are views that say `mut=True` and `mut=False`.
$`\mathsf{Pointer}[\mathit{type}, \mathit{origin}]` is the type of a pointer.
The section on the syntax of pointers gives its other names and origins.
:::

:::readable MojoGrimoire.Parse.textView MojoGrimoire.Parse.bareTextView
*Definition: the type of a view of a text.* `StringSpan[o]` is a view of a text whose
origin is `o`: `origin_of(p)` for a place, or `v.origin` for another view. `StringSpan`
with no origin takes that of the value, so it is the type of a parameter or of a
variable with a first value. As the type of an element, as in `List[StringSpan]`, or of a
variable with no value, it is incomplete and is rejected. The older name `StringSlice`
means the same, and `StringSpan[StaticConstantOrigin]` is `StaticString`.
:::

```pins
MojoGrimoire.Core.Name.keywords 16705694696628628281

MojoGrimoire.Parse.loopExits 504114154156664219

MojoGrimoire.Parse.keywords 13182644082259371033

MojoGrimoire.Parse.name 11033434168793813631

MojoGrimoire.Parse.memberName 738884926086085737

MojoGrimoire.Parse.fnRemoved 11418913149674622628

MojoGrimoire.Parse.declName 14020830145211832369

MojoGrimoire.Parse.nonDiscardName 9265006656993616539

MojoGrimoire.Parse.namedType 13104479324144579048

MojoGrimoire.Parse.ty 17133084253211079172

MojoGrimoire.Parse.typeArgument 2682898168490991389

MojoGrimoire.Parse.reservedWords 3170745568566422414

MojoGrimoire.Parse.unbindableNames 18313649824866871859

MojoGrimoire.Parse.bindingName 1782204436573647588

MojoGrimoire.Parse.expressionKeywords 8787286842338912527

MojoGrimoire.Parse.fnParams 1373579008691090495

MojoGrimoire.Parse.fnConv 5507441143185307144

MojoGrimoire.Parse.typeArgs 15958838934295243951

MojoGrimoire.Parse.appliedGenerics 9236024867036075726

MojoGrimoire.Parse.appliesHere 11055070640883273546

MojoGrimoire.Parse.heldType 11135220129100382810

MojoGrimoire.Parse.viewName? 4082834582365626378

MojoGrimoire.Parse.viewMut 11197351983360356590

MojoGrimoire.Parse.originPath 7601396701157422426

MojoGrimoire.Parse.originPlaces 2316204971265821610

MojoGrimoire.Parse.viewOrigin 1312474595681935654

MojoGrimoire.Parse.fnDefault 17942278132807670486

MojoGrimoire.Parse.word 14161192423671903780

MojoGrimoire.Parse.functionTrait 3401585425185642271

MojoGrimoire.Parse.writtenParams 16753078746495571188

MojoGrimoire.Parse.textView 15546385681446800892

MojoGrimoire.Parse.bareTextView 16998758143144136241

MojoGrimoire.Parse.abiEffect 9273732734901484451

MojoGrimoire.Parse.effects 18043837504134737374
```
