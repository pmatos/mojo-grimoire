import VersoManual
import MojoGrimoire.Parse.PointerSyntax
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of pointer types" =>

:::moduleDocs
:::

$$`\begin{array}{lcl}
\mathit{pointer} & ::= & (\mathsf{Pointer} \mid \mathsf{MutPointer} \mid \mathsf{ImmPointer})~\mathtt{[}(\mathsf{mut}~\mathtt{=}~(\mathsf{True} \mid \mathsf{False})\mathtt{,})^?~\mathit{type}~(\mathtt{,}~(\mathsf{origin}~\mathtt{=})^?~\mathit{origin})^?~\mathtt{]} \\
\mathit{origin} & ::= & \_ \mid \mathsf{origin\_of}\mathtt{(}\mathit{place}^{*}\mathtt{)} \mid x~\mathit{step}^{*}\mathsf{.origin} \mid o \\
\mathit{place} & ::= & x~\mathit{step}^{*} \\
\mathit{step} & ::= & \mathtt{.}f \mid \mathtt{[}n\mathtt{]} \mid \mathtt{[]}
\end{array}`

The places of `origin_of` are separated by commas, and $`o` is an origin
parameter of the function or one of the names of origins that the library
gives.

:::readable MojoGrimoire.Parse.namedOrigin?
*Definition: origins with a name.* The origins that name no variable are
untracked, static or of any value. The name says whether the pointer can change
its target: `MutAnyOrigin` can, `ImmAnyOrigin` only reads.
:::

:::readable MojoGrimoire.Parse.originConstants MojoGrimoire.Parse.untrackedName?
*Definition: other names of an origin.* A constant of the file may name such an
origin, as in `comptime Raw = MutUntrackedOrigin`. The result of a function and the
type of a view may have the origins `MutUntrackedOrigin` and
`ImmUntrackedOrigin`, or that of values that never die, `StaticConstantOrigin`, which a
pointer only reads.
:::

:::readable MojoGrimoire.Parse.pointerCast
*Definition: casts.*

$$`\begin{array}{lcl}
\mathit{cast} & ::= & e\mathsf{.unsafe\_bitcast}\mathtt{[}\mathit{type}\mathtt{]()} \mid e\mathsf{.unsafe\_origin\_cast}\mathtt{[}\mathit{origin}\mathtt{]()} \\
 & \mid & e\mathsf{.unsafe\_mut\_cast}\mathtt{[}(\mathsf{True} \mid \mathsf{False})\mathtt{]()}
\end{array}`

What a cast does not name stays as it is.
:::

:::readable MojoGrimoire.Parse.originBound? MojoGrimoire.Parse.mutBound? MojoGrimoire.Parse.paramPlace
*Definition: origin parameters.* A function takes an origin with
`[o: Origin]`, `[o: MutOrigin]` or `[o: ImmOrigin]`. A pointer with the origin
$`o` can then change its target when the caller's pointer can, always or
never. The bounds `Origin[mut=True]` and `Origin[mut=False]` are the last two,
and `Origin[mut=m]`, with a parameter `m: Bool`, is the first.
:::

:::readable MojoGrimoire.Parse.pointerPath MojoGrimoire.Parse.pointerPlaces MojoGrimoire.Parse.pointerOrigin
*Definition: written origins.* `origin_of()` with no place, and one that names
only untracked origins, is untracked. An index in an origin is a number, a variable or a field of one,
and its value has no meaning, since all elements have one origin. A literal or a type with arguments may stand where an
origin is expected, and is then rejected.
:::

:::readable MojoGrimoire.Parse.refPlaces
*Definition: the origin of a reference.* The places in `ref [x, y.f, zs[0]] T`
are separated by commas. Each is a parameter or a part of one, an origin
parameter, or `origin_of(…)` with such places.
:::

:::readable MojoGrimoire.Parse.pointerArgs MojoGrimoire.Parse.pointerApplied MojoGrimoire.Parse.typedSpan MojoGrimoire.Parse.viewApplied
*Definition: the arguments of a pointer type.* `Pointer[T]` with no origin can
stand before the arguments of an initializer, as in `Pointer[T](to=x)`, and
nowhere else.
:::

:::readable MojoGrimoire.Parse.originName MojoGrimoire.Parse.paramOrigin
*Definition: the origin parameter of a struct.* Inside the struct, its origin
parameter $`o` is written `Self.o`. A lone `self.o`, as in `ref [self.o] Int`, means the same.
:::

:::readable MojoGrimoire.Parse.namedByParam
*Definition: views with an origin parameter.* `Span[T, o]` and `StringSpan[o]`, with
an origin parameter $`o` of the function, `Self.o` of the struct or an origin of any value, name the origin
of the view. A view of a text only reads. So an argument never gives its
origin to a parameter $`o` with the bound `Origin` or `MutOrigin`, only to one with
the bound `ImmOrigin`.
:::

:::readable MojoGrimoire.Parse.HeldArgs MojoGrimoire.Parse.heldArgs MojoGrimoire.Parse.heldType? MojoGrimoire.Parse.selfType
*Definition: the arguments of such a struct.* In brackets after its name, a
struct takes one origin for each origin parameter, by position or by name, among
the arguments for its other parameters.
An argument `_` leaves its origin to the value, and `...` leaves all that
follow. `V` alone leaves all of them to the value. In a type, brackets that leave out an
origin with no `...` are `arityMismatch`, and so are brackets with more than the struct takes. In a call, `V[Int](x)`, the arguments give what the
brackets leave out. In the struct, `Self` has the struct's own origins. An origin says itself whether its value
can change, whatever the parameter that takes it asks for.
:::

:::readable MojoGrimoire.Parse.boundArgument MojoGrimoire.Parse.layoutArgument
*Rule: an origin left out inside brackets.* Let `V` be a pointer, a view or a struct with an origin parameter, and let it
be an argument in the brackets of another type or of a function.

- Its name alone is a `typeMismatch` wherever it stands: `List[V]`, `Optional[V]`, `f[V]()`. So it is when a constant
  gives the name, `comptime W = V`, and when the value holds nothing.
- `V[_]` may stand in the type of a parameter, at any depth, also in that of a method, of a `lambda` and of a parameter
  of a function type. `xs: List[V[_]]` takes a list of views of any origin.
- Anywhere else `V[_]` is a `typeMismatch`: in the type of a variable, a field, a result or an `out` parameter, in a
  constant, and in the brackets of a call.

These errors come in the order of the types in the declaration. In `V[T, _]`, a name $`T` that nothing declares comes
first, as `unknownVariable`. The brackets of `size_of` and `align_of` are no brackets of a type, and have a rule of their
own (`MojoGrimoire.Check.layoutError?`).
:::

:::readable MojoGrimoire.Parse.foreignPointer? MojoGrimoire.Parse.bracketsFollow MojoGrimoire.Parse.foreignHere MojoGrimoire.Parse.foreignMade
*Definition: pointers of C.* `CStringSpan[o]` is the type of a text for C with the
origin `o`. `OpaquePointer[o]`, `MutOpaquePointer[o]` and `ImmOpaquePointer[o]` are
pointers to something whose type the program does not know. A file must import
each of these names. Such a name before brackets is that of a type unless a
variable has it.
:::

:::readable MojoGrimoire.Parse.castNext
*Definition: the conversion `cast`.* `x.cast[DType.t]()` is the conversion
`SIMD[DType.t](x)` unless the program declares a method `cast` of its own.
:::

```pins
MojoGrimoire.Parse.mutBound? 5005030129648347289

MojoGrimoire.Parse.paramPlace 4855404300177655166

MojoGrimoire.Parse.refPlaces 9501777192205658565

MojoGrimoire.Parse.namedOrigin? 18295576585456522020

MojoGrimoire.Parse.originBound? 7183903736984859640

MojoGrimoire.Parse.pointerPath 3391978014470395518

MojoGrimoire.Parse.pointerPlaces 15269358182451371903

MojoGrimoire.Parse.pointerOrigin 7809584915569818496

MojoGrimoire.Parse.pointerArgs 11899159192229463895

MojoGrimoire.Parse.pointerApplied 17946473749394083565

MojoGrimoire.Parse.originConstants 2985617008820772206

MojoGrimoire.Parse.untrackedName? 4602820757689260484

MojoGrimoire.Parse.pointerCast 11143356371588834118

MojoGrimoire.Parse.foreignPointer? 10657427560421546882

MojoGrimoire.Parse.bracketsFollow 2261783017131079770

MojoGrimoire.Parse.foreignHere 17089979884321121035

MojoGrimoire.Parse.foreignMade 9192567448167818276

MojoGrimoire.Parse.castNext 13554644677948137034

MojoGrimoire.Parse.originName 9475774401695096275

MojoGrimoire.Parse.paramOrigin 1950707357318502442

MojoGrimoire.Parse.heldArgs 10227455194917444721

MojoGrimoire.Parse.heldType? 16588783620344738444

MojoGrimoire.Parse.boundArgument 9490673382736240190

MojoGrimoire.Parse.layoutArgument 6826322552908724427

MojoGrimoire.Parse.selfType 9597787737876792744

MojoGrimoire.Parse.namedByParam 11087768444378545322

MojoGrimoire.Parse.typedSpan 10534331818392372070

MojoGrimoire.Parse.viewApplied 13923033560290463498

MojoGrimoire.Parse.HeldArgs 17155694401469565018

```
