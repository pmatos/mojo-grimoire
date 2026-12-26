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

:::readable MojoGrimoire.Parse.raising MojoGrimoire.Parse.funDecl
*Definition: functions.*

$$`\begin{array}{lcl}
\mathit{fun} & ::= & \mathsf{def}~f~\mathit{tparams}^?(\mathit{param}^*)~\mathit{effects}~(\to \mathit{result})^?~(\mathsf{where}~e)^?~\mathit{block} \\
\mathit{result} & ::= & \mathit{type} \mid \mathsf{ref}~[x^+]~\mathit{type}
\end{array}`

A function
without a result returns $`\mathsf{None}`. The effects `raises` and `abi(s)`
are written as in a function type, but never `thin`, and are part of the
function's type. An `abi(e)` whose value has to be computed stands among the decorators
of the function until it is known. A type after `raises` is that of the errors, `Error` when none is
written. A call that may raise requires a surrounding handler or a
function that declares `raises`. A result `ref [a, b] T` is a reference with the origins of the
parameters named, or of parts of them, such as `ref [a.x]`; it names at least one. In either kind of result,
`lambda:` starts a `lambda`, which is no type. The syntax
error falls at the first token of its body or, if absent, at the end
of the file. A method's name may be a
keyword, `_`, `None` or `__is_run_in_comptime_interpreter` (`memberName`).
The decorators of a function say what its body may be (`markUnfit`).
A free function or a parameter may have none of these names
(`nonDiscardName`). Each parameter is in scope in the types of later
parameters, the result and the body, `*xs` as `xs`. For example, in
`def f(List: Int, x: List[1])` the first parameter hides `List`
in the type of the second, so the brackets denote a subscript.
A function or a method may take type parameters, each a name with the
traits that bound it, which make it generic; the
program records them with the function, or with the method's struct. Other
parameters in brackets and a claim after `where` are recorded in the same way
(`addSignature`).
A parameter of type `Some[Writer]`, or of a type parameter bounded by
`Writer` alone, takes any writer, and such a type parameter makes no function
generic unless the body names it. In the methods `write_to` and `write_repr_to` it
never does: what prints a value gives them their writer, whose type stays unknown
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
it is passed, or of what it is passed for a parameter `ref [o] a: T`. A call
does not write it, and it makes no function generic. At least one parameter
must have the origin $`o`. The list `[m: Bool, //, o: Origin[mut=m]]` means
the same as `[o: Origin]`.
:::

:::readable MojoGrimoire.Parse.writtenParts MojoGrimoire.Parse.FnParams.writtenParts
*Definition: the origins that a type names.* An origin parameter can also stand inside
the arguments of a type: in $`t` of `Tuple[Pointer[T, o], Int]`, `Optional[Pointer[T, o]]`
and lists of these.
:::

:::readable MojoGrimoire.Parse.sharedParams MojoGrimoire.Parse.withPlaces MojoGrimoire.Parse.madeOrigins MojoGrimoire.Parse.withShared
*Definition: what an origin parameter stands for.* When no pointer that the
function takes has the origin $`o`, then in the type of the result and in the
body, $`o` stands for the places passed for the parameters `ref [o] a: T`. So in
```
def f[o: Origin](ref [o] a: T) -> Pointer[T, o]:
```

the result points to what is passed for `a`. A result `ref [b] T`, where the
parameter `b` is written `ref [a, c] b: T`, is a reference into both `a` and
`c`, whichever of them the call passes for `b`. In the type of the `self` that an initializer
makes, what stands for a parameter `[o: MutOrigin]` of the struct can be changed (`madeOrigins`).
:::

:::readable MojoGrimoire.Parse.keywordInit
*Definition: the copy and the move initializer.* Two initializers with
one keyword-only parameter have a meaning of their own: the copy
initializer, `__init__(out self, *, copy: Self)`, and the move
initializer, `__init__(out self, *, deinit move: Self)`, with the
struct's name or `Self` as the type.
:::

:::readable MojoGrimoire.Parse.receiverFirst
*Rule: the value that is made or destroyed.* The `out` parameter of `__init__` may stand
anywhere among the parameters and may have any name. It is the new value, and the
body knows it by that name alone: after `def __init__(n: Int, out t: Self)`, the
body writes `t.n = n`, and `self` is an unknown name there. No call passes it, so
the other parameters bind as if it stood first. The `deinit` parameter of a
destructor may have any name too.
:::

:::readable MojoGrimoire.Parse.takesImplicit MojoGrimoire.Parse.misplaceImplicit MojoGrimoire.Parse.checkImplicit
*Rule: implicit initializers.* `@implicit` stands only before an `__init__`
that a call with one positional argument can run: some parameter after
`out self` takes it, which may be `*xs`, and any other has a default value or
takes any number of arguments. One that can be given only by keyword needs a
default value. On any other method, and on an initializer that copies or moves,
it is an `invalidDecorator` of the declaration, and converts nothing.
:::

:::readable MojoGrimoire.Parse.markStatic
*Definition: static methods.* The decorator `@staticmethod` is read before the
method, and recorded with it once the method is read.
:::

```pins
MojoGrimoire.Parse.funDecl 14274299793708581278

MojoGrimoire.Parse.sharedParams 1086528929780609681

MojoGrimoire.Parse.withShared 7201669554107178135

MojoGrimoire.Parse.keywordInit 10003084560155904936

MojoGrimoire.Parse.checkImplicit 11128302970523664886

MojoGrimoire.Parse.takeOrigins 4007202715278478917

MojoGrimoire.Parse.receiverFirst 14137160256349256647

MojoGrimoire.Parse.raising 17059223111077109352

MojoGrimoire.Parse.withPlaces 11261994065177769789

MojoGrimoire.Parse.writtenParts 5453074168051194079

MojoGrimoire.Parse.FnParams.writtenParts 7073588397371922396

MojoGrimoire.Parse.markStatic 16182648551522817378

MojoGrimoire.Parse.madeOrigins 6540637027611214978

MojoGrimoire.Parse.takesImplicit 12042588929475783776

MojoGrimoire.Parse.misplaceImplicit 788228551899588601
```
