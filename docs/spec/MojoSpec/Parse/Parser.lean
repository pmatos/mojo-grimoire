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

#doc (Manual) "Types: readable blocks" =>

:::moduleDocs
:::

The types of the concrete syntax. A type that a
program leaves implicit is written $`?` here; the section on type
inference says which type it stands for.

:::readable MojoGrimoire.Parse.bareTy MojoGrimoire.Parse.ty MojoGrimoire.Parse.namedType MojoGrimoire.Parse.typeArgument MojoGrimoire.Parse.fnParams MojoGrimoire.Parse.fnDefault MojoGrimoire.Parse.abiEffect MojoGrimoire.Parse.effects MojoGrimoire.Parse.functionTrait MojoGrimoire.Parse.typeArgs MojoGrimoire.Parse.heldType MojoGrimoire.Parse.writtenParams
*Definition: types.*

$$`\begin{array}{lcl}
\mathit{type} & ::= & \mathit{num} \mid \mathsf{Bool} \mid \mathsf{None} \mid \mathsf{String} \\

 & \mid & \mathsf{List}[\mathit{type}] \mid \mathsf{Array}[\mathit{type}, n] \mid \mathsf{List} \mid \mathsf{Array} \\
 & \mid & \mathsf{Tuple}[\mathit{type}^*] \mid \mathsf{Optional}[\mathit{type}] \mid (\mathit{type}^*) \\
 & \mid & \mathsf{Dict}[\mathit{type}, \mathit{type}] \mid \mathsf{DictEntry}[\mathit{type}, \mathit{type}] \mid \mathsf{Set}[\mathit{type}] \\
 & \mid & \mathsf{BitSet}[n] \\
 & \mid & \mathsf{Span}[\mathit{type}, \mathit{origin}] \mid n \\
 & \mid & \mathsf{type\_of}(e) \mid (\mathit{type}) \\
 & \mid & \mathit{name} \mid \mathit{name}~\mathit{args}~(.x \mid \mathit{args})^* \\
 & \mid & \mathsf{type\_of}(e)~(.x \mid \mathit{args})^* \\
 & \mid & \mathit{type}~(.x)^+ \\
 & \mid & \mathsf{def}(\mathit{fparam}^*)~\mathit{effects}~(\to (\mathsf{ref}[p^+])^?~\mathit{type})^? \\
\mathit{fparam} & ::= & \mathit{fconv}^?~({*} \mid {*}{*})^?~(x^?:)^?~\mathit{type}~(=~\mathit{literal})^? \mid {*} \mid {/} \\
\mathit{fconv} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{var} \mid \mathsf{ref} \\
\mathit{effects} & ::= & (\mathsf{thin} \mid \mathsf{raises}~\mathit{type}^? \mid \mathsf{abi}(s) \mid \mathsf{abi}(.x))^* \\
\mathit{num} & ::= & \mathsf{Int} \mid \mathsf{Int8} \mid \mathsf{UInt8} \mid \cdots \\
 & \mid & \mathsf{Scalar}[\mathsf{DType}.x] \mid \mathsf{SIMD}[\mathsf{DType}.x, e] \\
\mathit{origin} & ::= & \_ \mid \mathsf{origin\_of}(p^+) \mid x.\mathsf{origin}
\end{array}`

`List` and `Array` may stand without their parameters, or with `[_]` or
`[...]`, where the value of a variable or an argument gives them (`bareDecl`). A number type
is written by its name or through the field $`x` of `DType`
that stands for it (`MojoGrimoire.Core.NumTy`). An integer literal $`n` read as a type is a value where a type is
expected, which is rejected later (`literalTy`). A function type that is not
`thin` is a trait, not a type, and its text is its name. A function type's
parameters are separated by commas, and a parameter
with no convention is $`\mathsf{read}`. The markers `*` and `/` stand among them
as in a declaration, and a default value is an integer, a Boolean or a string literal. An unnamed parameter may have
a colon before the type. The first `mut` in `def(mut: Int) thin` makes
the parameter mutable. In `def(imm mut: Int) thin`, `mut` names the
parameter. Each named parameter is in scope in later parameter types
and in the result, also in the places that a result by reference names. If a struct is called `mut`, `def(imm mut) thin` takes an
unnamed parameter of that type. A parameter cannot be named `_`, `None`
or `__is_run_in_comptime_interpreter`. A function type with no result
returns $`\mathsf{None}`. A leading `read` is a syntax error, as in a
declaration, and so are a parameter with the convention `out` or
`deinit`, `ref` before a `*`, a function type with no `thin`, and an effect written twice. The
effects stand in any order. `abi(s)` holds a text, `"C"` or `"c"` for the
conventions of C, `"Mojo"` or `"mojo"` for those of a function that has no
`abi`. The conventions of C exclude `raises`, a syntax error. Any other text
is rejected later (`abiError`). The `abi(e)` of a function may hold any other
value that is known when the program is compiled (`namedConvention`), and that of a
function type may not in the subset.

The size $`n` of an array is an integer literal, or a value known at compile
time. A name with arguments in brackets is the type that a declaration with
parameters makes of them, and a name after a type is a member of it. When a local value
hides `List` or `Array`, the brackets denote a subscript on that
value, as described under expressions. A type used as an index operand
has the same spelling, `String` included. Any other expression may stand in the place of a type (`typeOrExpression`). Any other name is the
name of a struct, which validation looks up. In the syntax, $`?` stands
for a type that the program leaves to inference. $`\mathsf{None}` as the
type argument of a list or an array is a value where Mojo expects a
type, which is invalid: `typeArgument` reads it as $`?`, which validation
rejects as `invalidType`. The arguments of `Tuple` are separated by
commas, and one may follow the last. `(A, B)` is read where a type is
expected, but it is a value, which is rejected later (`tupleOfTypes`).
`(A)` is the type `A`. A comma may follow the argument of `List` too.
`type_of(e)` is the type of the value of $`e`.
A type whose values hold views, such as an optional view, is outside the subset,
except a list of views of a text. The section on the syntax of views gives the
parts of the type of a view.
$`\mathsf{Pointer}[\mathit{type}, \mathit{origin}]` is the type of a pointer.
The section on the syntax of pointers gives its other names and origins.
:::

```pins
MojoGrimoire.Parse.abiEffect 2234155583639611677

MojoGrimoire.Parse.effects 6701622690528043456

MojoGrimoire.Parse.namedType 13104479324144579048

MojoGrimoire.Parse.ty 4319558573732215246

MojoGrimoire.Parse.typeArgument 2682898168490991389

MojoGrimoire.Parse.fnParams 6103032844972468822

MojoGrimoire.Parse.typeArgs 15958838934295243951

MojoGrimoire.Parse.heldType 16161767461194987439

MojoGrimoire.Parse.fnDefault 1446533602258100939

MojoGrimoire.Parse.functionTrait 17049494224781683363

MojoGrimoire.Parse.writtenParams 8662959270407215196

MojoGrimoire.Parse.bareTy 16199029039779614658
```
