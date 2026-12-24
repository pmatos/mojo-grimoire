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
`ImmUntrackedOrigin`.
:::

:::readable MojoGrimoire.Parse.pointerCast
*Definition: casts.*

$$`\begin{array}{lcl}
\mathit{cast} & ::= & e\mathsf{.unsafe\_bitcast}\mathtt{[}\mathit{type}\mathtt{]()} \mid e\mathsf{.unsafe\_origin\_cast}\mathtt{[}\mathit{origin}\mathtt{]()} \\
 & \mid & e\mathsf{.unsafe\_mut\_cast}\mathtt{[}(\mathsf{True} \mid \mathsf{False})\mathtt{]()}
\end{array}`

What a cast does not name stays as it is.
:::

:::readable MojoGrimoire.Parse.originBound?
*Definition: origin parameters.* A function takes an origin with
`[o: Origin]`, `[o: MutOrigin]` or `[o: ImmOrigin]`. A pointer with the origin
$`o` can then change its target when the caller's pointer can, always or
never.
:::

:::readable MojoGrimoire.Parse.pointerPath MojoGrimoire.Parse.pointerPlaces MojoGrimoire.Parse.pointerOrigin
*Definition: written origins.* `origin_of()` with no place, and one that names
only untracked origins, is untracked. An index in an origin must be a constant,
and its value has no meaning, since all elements have one origin.
:::

:::readable MojoGrimoire.Parse.pointerArgs MojoGrimoire.Parse.pointerApplied
*Definition: the arguments of a pointer type.* `Pointer[T]` with no origin can
stand before the arguments of an initializer, as in `Pointer[T](to=x)`, and
nowhere else.
:::

:::readable MojoGrimoire.Parse.opaqueImports MojoGrimoire.Parse.foreignPointer? MojoGrimoire.Parse.bracketsFollow MojoGrimoire.Parse.foreignHere MojoGrimoire.Parse.foreignMade
*Definition: pointers of C.* `CStringSpan[o]` is the type of a text for C with the
origin `o`. `OpaquePointer[o]`, `MutOpaquePointer[o]` and `ImmOpaquePointer[o]` are
pointers to something whose type the program does not know. A file must import
each of these names. Such a name before brackets is that of a type unless a
variable has it. The program keeps all three of the second kind when the file
imports one, because its text says of each such type what it may do.
:::

:::readable MojoGrimoire.Parse.orderingNext MojoGrimoire.Parse.orderingArgument MojoGrimoire.Parse.fenceNext MojoGrimoire.Parse.fenceCall
*Definition: orderings of atomic operations.*

$$`\begin{array}{lcl}
\mathit{ordering} & ::= & [\mathsf{ordering} = \mathsf{Ordering}^? . x] \\
\mathit{fence} & ::= & \mathsf{fence}~([\mathsf{Ordering}^? . x])^?~()
\end{array}`

The ordering stands between the name of an operation of an `Atomic` and its
arguments. A `load` cannot release, a `store` cannot acquire, and a `fence` cannot
be `relaxed`, so these are outside the subset.
A name that is no ordering is an unknown attribute.
:::

:::readable MojoGrimoire.Parse.castNext
*Definition: the conversion `cast`.* `x.cast[DType.t]()` is a conversion unless
the program declares a method `cast` of its own.
:::

```pins
MojoGrimoire.Parse.namedOrigin? 15026830487540578729

MojoGrimoire.Parse.originBound? 7183903736984859640

MojoGrimoire.Parse.pointerPath 11257653208464581926

MojoGrimoire.Parse.pointerPlaces 7610346083448225915

MojoGrimoire.Parse.pointerOrigin 363155495538962524

MojoGrimoire.Parse.pointerArgs 11899159192229463895

MojoGrimoire.Parse.pointerApplied 17946473749394083565

MojoGrimoire.Parse.originConstants 2985617008820772206

MojoGrimoire.Parse.untrackedName? 14549115127219251831

MojoGrimoire.Parse.pointerCast 11143356371588834118

MojoGrimoire.Parse.foreignPointer? 8775039136595647737

MojoGrimoire.Parse.bracketsFollow 2261783017131079770

MojoGrimoire.Parse.foreignHere 17089979884321121035

MojoGrimoire.Parse.foreignMade 9192567448167818276

MojoGrimoire.Parse.opaqueImports 12333020448051110341

MojoGrimoire.Parse.orderingNext 808374084982224458

MojoGrimoire.Parse.orderingArgument 12942055258014358593

MojoGrimoire.Parse.fenceNext 735889989253213215

MojoGrimoire.Parse.fenceCall 14177893277649164363

MojoGrimoire.Parse.castNext 13554644677948137034
```
