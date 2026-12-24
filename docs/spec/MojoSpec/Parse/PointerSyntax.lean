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

:::readable MojoGrimoire.Parse.originBound? MojoGrimoire.Parse.mutBound? MojoGrimoire.Parse.paramPlace
*Definition: origin parameters.* A function takes an origin with
`[o: Origin]`, `[o: MutOrigin]` or `[o: ImmOrigin]`. A pointer with the origin
$`o` can then change its target when the caller's pointer can, always or
never. The bounds `Origin[mut=True]` and `Origin[mut=False]` are the last two,
and `Origin[mut=m]`, with a parameter `m: Bool`, is the first.
:::

:::readable MojoGrimoire.Parse.pointerPath MojoGrimoire.Parse.pointerPlaces MojoGrimoire.Parse.pointerOrigin
*Definition: written origins.* `origin_of()` with no place, and one that names
only untracked origins, is untracked. An index in an origin must be a constant,
and its value has no meaning, since all elements have one origin.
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

:::readable MojoGrimoire.Parse.heldParams MojoGrimoire.Parse.heldStructsOf
*Definition: structs with origin parameters.* A struct takes origins in the same
forms as a function, `struct V[o: Origin, q: MutOrigin]`. A type can name the
struct before its declaration.
:::

:::readable MojoGrimoire.Parse.originName MojoGrimoire.Parse.paramOrigin
*Definition: the origin parameter of a struct.* Inside the struct, its origin
parameter $`o` is written `Self.o`.
:::

:::readable MojoGrimoire.Parse.namedByParam
*Definition: views with an origin parameter.* `Span[T, o]` and `StringSpan[o]`, with
an origin parameter $`o` of the function or `Self.o` of the struct, name the origin
of the view. A view of a text only reads. So an argument never gives its
origin to a parameter $`o` with the bound `Origin` or `MutOrigin`, only to one with
the bound `ImmOrigin`.
:::

:::readable MojoGrimoire.Parse.heldArgs MojoGrimoire.Parse.heldType? MojoGrimoire.Parse.selfType
*Definition: the arguments of such a struct.* In brackets after its name, a
struct takes one origin for each origin parameter, by position or by name.
An argument `_` leaves its origin to the value, and `...` leaves all that
follow. `V` alone leaves all origins to the value. In the struct, `Self` has the
struct's own origins.
:::

```pins
MojoGrimoire.Parse.mutBound? 5005030129648347289

MojoGrimoire.Parse.paramPlace 4855404300177655166

MojoGrimoire.Parse.refPlaces 14445054308977256625

MojoGrimoire.Parse.namedOrigin? 15026830487540578729

MojoGrimoire.Parse.originBound? 7183903736984859640

MojoGrimoire.Parse.pointerPath 11257653208464581926

MojoGrimoire.Parse.pointerPlaces 7610346083448225915

MojoGrimoire.Parse.pointerOrigin 16046881804128920717

MojoGrimoire.Parse.pointerArgs 11899159192229463895

MojoGrimoire.Parse.pointerApplied 17946473749394083565

MojoGrimoire.Parse.heldParams 657706064663980295

MojoGrimoire.Parse.heldStructsOf 12732780590238739026

MojoGrimoire.Parse.originName 17573715768976728691

MojoGrimoire.Parse.paramOrigin 1950707357318502442

MojoGrimoire.Parse.heldArgs 4051319398425512067

MojoGrimoire.Parse.heldType? 2680732381385993218

MojoGrimoire.Parse.selfType 9597787737876792744

MojoGrimoire.Parse.namedByParam 7969316138050396847

MojoGrimoire.Parse.typedSpan 10534331818392372070

MojoGrimoire.Parse.viewApplied 13923033560290463498
```
