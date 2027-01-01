import VersoManual
import MojoGrimoire.Comptime.Origins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins in the types for type parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.paramOrigins
*Definition: the origins of type arguments.* Each type argument brings its origins (`originsIn`), in the
order of the type parameters.
:::

:::readable MojoGrimoire.Comptime.closedPack MojoGrimoire.Comptime.closedParams
*Rule: a type argument with an origin.* With `def f[T: Copyable](x: T) -> T`, the
call `f(Pointer(to=a))` does what a call of
`def f[o: Origin](x: Pointer[Int, o]) -> Pointer[Int, o]` does. Its result points
into `a`, so `a` lives as long as the result is used, and a move of `a` ends it. Two
parameters of the type `T` have one origin: in `pick(Pointer(to=a), Pointer(to=b))` with
`def pick[T: Copyable](x: T, y: T)` the second argument is no `T`. The types that `*Ts` stands for have origins of their own each, so
`def show[*Ts: Writable](*xs: *Ts)` takes two t-strings that show different variables.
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

:::readable MojoGrimoire.Comptime.State.givenKind
*Rule: an origin given in a type argument.* In `def f[o: Origin](p: Pointer[Int, o]) -> Box[V[o]]`, the struct `V` may
have a parameter `[o: MutOrigin]`. The function may not change what its `o` names, so this is `typeMismatch`, as `V[o]` alone is.
:::

```pins

MojoGrimoire.Comptime.paramOrigins 12480670131343810818

MojoGrimoire.Comptime.closedParams 2527849063492639897

MojoGrimoire.Comptime.State.ownStruct 6284970535104091651

MojoGrimoire.Comptime.withOrigins 3563317612459642548

MojoGrimoire.Comptime.State.settled 18035630480601004465

MojoGrimoire.Comptime.originPart? 2488884621644242398

MojoGrimoire.Comptime.givenOrigin? 8980223864633625641

MojoGrimoire.Comptime.ownCopy? 17794849620575007774

MojoGrimoire.Comptime.closedPack 12660895702391723932

MojoGrimoire.Comptime.State.givenKind 10018365639515623425
```
