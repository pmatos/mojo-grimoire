import VersoManual
import MojoGrimoire.Parse.FunDecl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.FunDecl`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Function declarations: readable blocks" =>

:::moduleDocs
:::

The syntax of a function's declaration, which a method shares.

:::readable MojoGrimoire.Parse.conv MojoGrimoire.Parse.params MojoGrimoire.Parse.originNames MojoGrimoire.Parse.funDecl
*Definition: functions.*

$$`\begin{array}{lcl}
\mathit{fun} & ::= & \mathsf{def}~f~\mathit{tparams}^?(\mathit{param}^*)~\mathsf{raises}^?~(\to \mathit{result})^?~(\mathsf{where}~e)^?~\mathit{block} \\
\mathit{param} & ::= & \mathit{conv}^?~x~(:\mathit{type})^?~(=~e)^? \\
\mathit{conv} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{var} \mid \mathsf{ref} \mid \mathsf{out} \mid \mathsf{deinit} \\
\mathit{result} & ::= & \mathit{type} \mid \mathsf{ref}~[x^+]~\mathit{type}
\end{array}`

`imm` is $`\mathsf{read}`, as is a parameter without a convention, and
`var` is $`\mathsf{owned}`. At the start of a parameter `read` is a
syntax error, and `imm`, `mut`, `out` and `deinit` each require a name
after them. Thus `mut: Int` lacks a name and `mut mut: Int` names a
mutable parameter `mut`. A parameter cannot be named `_`. The name
`owned` in `owned xs: T` lacks a type. A method's first input may omit its
type even when a result comes first. The same holds for `out self` in
an initializer. Omitting the type of a later method input gives
`invalidType`, even when that input is named `self`. A function
without a result returns $`\mathsf{None}`. `raises` is part of the
function type. A call that may raise requires a surrounding handler or a
function that declares `raises`. A result `ref [a, b] T` is a reference with the origins of the
parameters named; it names at least one. In either kind of result,
`lambda:` starts a lambda expression, outside the subset. The syntax
error falls at the first token of its body or, if absent, at the end
of the file. A method's name may be a
keyword, `_`, `None` or `__is_run_in_comptime_interpreter` (`memberName`).
A parameter passed `imm` or `var` may have a default value
$`= e`, and every parameter after one that has a default value has one
too; the program records the values with the function. A free function
or a parameter may have none of these names
(`nonDiscardName`). Each parameter is in scope in the types of later
parameters, the result and the body. For example, in
`def f(List: Int, x: List[1])` the first parameter hides `List`
in the type of the second, so the brackets denote a subscript.
A function or a method may take type parameters, each a name with the
traits that bound it, which make it generic; the
program records them with the function, or with the method's struct. Other
parameters in brackets and a claim after `where` are recorded in the same way
(`addSignature`).
A parameter of type `Some[Writer]`, or of a type parameter bounded by
`Writer` alone, is a `String` parameter, as `String` is the subset's only
`Writer`, and such a type parameter makes no function generic
(`someType`, `writerParams`, `writerMisused`).
Each function is recorded with the lines where the statements of its
body start, the struct it belongs to, the line of its `def` and whether it declares
`raises`, for overload resolution and the permission to propagate errors.
A result that is a view names its origin in its type, as in
`-> Span[Int, origin_of(xs[0])]`. In `ref [s.origin] T`, `s` is a parameter
that is a view.
:::

:::readable MojoGrimoire.Parse.takeOrigins
*Rule: origin parameters.* A function that takes `[o: Origin]`,
`[o: MutOrigin]` or `[o: ImmOrigin]` names by $`o` the origin of a pointer that
it is passed. A call does not write it, and it makes no function generic.
:::

:::readable MojoGrimoire.Parse.marker
*Rule: the markers.* A `/` after a parameter makes those before it
positional-only, and a `*` before one makes those after it keyword-only. A
parameter list has at most one of each, `/` first. It does not start with `/`
or end with `*`.
:::

:::readable MojoGrimoire.Parse.keywordInit
*Definition: the copy and the move initializer.* Two initializers with
one keyword-only parameter have a meaning of their own: the copy
initializer, `__init__(out self, *, copy: Self)`, and the move
initializer, `__init__(out self, *, deinit move: Self)`, with the
struct's name or `Self` as the type.
:::

:::readable MojoGrimoire.Parse.MethodDecorator MojoGrimoire.Parse.methodDecorator
*Definition: decorated methods.* A method of a struct or a trait may follow
`@staticmethod`, on a line of its own: it is static, and takes no
receiver. An `__init__` may follow `@implicit`: it converts a value where one
of its struct is expected. Any other decorator before a method is a syntax
error, and so is either of the two before a free function, as an unknown
decorator there.
:::

:::readable MojoGrimoire.Parse.checkImplicit
*Rule: implicit initializers.* `@implicit` stands only before an `__init__`
that a call with one positional argument can run: it has a parameter after
`out self`, and any others have default values.
:::

```pins
MojoGrimoire.Parse.conv 12668797923672966700

MojoGrimoire.Parse.params 1139059368481980302




MojoGrimoire.Parse.originNames 1063137056581222404

MojoGrimoire.Parse.funDecl 8005312445811743070

MojoGrimoire.Parse.keywordInit 10003084560155904936


MojoGrimoire.Parse.marker 7921185387501102432


MojoGrimoire.Parse.MethodDecorator 15226193887309229663

MojoGrimoire.Parse.methodDecorator 6789033345274465069

MojoGrimoire.Parse.checkImplicit 11573886887797530435

MojoGrimoire.Parse.takeOrigins 8123338890909628738

```
