import VersoManual
import MojoGrimoire.Comptime.Origins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins in the types for type parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.originsIn MojoGrimoire.Comptime.paramOrigins
*Definition: the origins that a type brings.* The type of a pointer, of a view or of a
struct that holds one names the places that it may point into. A list or an
array of such values brings the origins of its elements.
:::

:::readable MojoGrimoire.Comptime.broughtName MojoGrimoire.Comptime.broughtOrigin MojoGrimoire.Comptime.closedTy MojoGrimoire.Comptime.closedParams
*Rule: a type argument with an origin.* With `def f[T: Copyable](x: T) -> T`, the
call `f(Pointer(to=a))` does what a call of
`def f[o: Origin](x: Pointer[Int, o]) -> Pointer[Int, o]` does. Its result points
into `a`, so `a` lives as long as the result is used, and a move of `a` ends it. Two
parameters of the type `T` have one origin: in `pick(Pointer(to=a), Pointer(to=b))` with
`def pick[T: Copyable](x: T, y: T)` the second argument is no `T`.
:::

:::readable MojoGrimoire.Comptime.State.ownStruct MojoGrimoire.Comptime.withOrigins MojoGrimoire.Comptime.State.settled MojoGrimoire.Comptime.ownCopy?
*Rule: a struct of such a type.* `Box[Pointer[Int, origin_of(a)]]` is
a struct with the origin of `a`, as if it were declared with an origin parameter:
`a` lives as long as the box is used. The origins that a struct declares itself
come before those that its types bring.
:::

:::readable MojoGrimoire.Comptime.originPart? MojoGrimoire.Comptime.givenOrigin?
*Definition: an origin in brackets.* `origin_of(a, b.x)` names the places it lists. A
name that is no type and no value is an origin parameter, and `_` leaves the
origin to the argument.
:::

```pins

MojoGrimoire.Comptime.originsIn 8699890816621875810

MojoGrimoire.Comptime.paramOrigins 4541364146078053858

MojoGrimoire.Comptime.broughtName 9368159875766085542

MojoGrimoire.Comptime.broughtOrigin 9002202953568939743

MojoGrimoire.Comptime.closedTy 6615011716514037240

MojoGrimoire.Comptime.closedParams 7442247709542319854

MojoGrimoire.Comptime.State.ownStruct 6284970535104091651

MojoGrimoire.Comptime.withOrigins 3563317612459642548

MojoGrimoire.Comptime.State.settled 18035630480601004465

MojoGrimoire.Comptime.originPart? 2488884621644242398

MojoGrimoire.Comptime.givenOrigin? 8980223864633625641

MojoGrimoire.Comptime.ownCopy? 17794849620575007774
```
