import VersoManual
import MojoGrimoire.Interp.MadeCopies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Interp.MadeCopies` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What a copy by keyword makes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.refersAtTop
*Definition: a call that returns a reference.* It makes no value: what it refers to
stays where it is.
:::

:::readable MojoGrimoire.Interp.copiesHeld MojoGrimoire.Interp.givesCopy
*Rule: a copy moves nowhere.* When `T(copy=x)` copies $`x`, the copy that the copy
initializer makes is the value of the whole expression. When $`x` moves instead, at
its last use, it moves once.
:::

:::readable MojoGrimoire.Interp.argumentOf MojoGrimoire.Interp.receiverOf MojoGrimoire.Interp.heldArgument
*Rule: `T(copy=x)` as an argument.* A parameter that reads or owns its argument
takes $`x` itself: in `f(T(copy=x))` at the last use of $`x`, nothing moves for a `read`
parameter. The same holds for the receiver of a method that reads or owns `self`,
for the arguments of a constructor, for the methods of a list that take a value, and for the
value of an `Optional`. It does not hold in these places, where the value is made and moves:

- a `ref` or `mut` parameter, and an element of `*xs`;
- an argument or a receiver that the result of the call may refer to;
- an $`x` that is a call that returns a reference, since what it refers to is copied.
:::


```pins
MojoGrimoire.Interp.refersAtTop 7079829167466537655

MojoGrimoire.Interp.copiesHeld 64576831607733332

MojoGrimoire.Interp.givesCopy 17210380458213934403

MojoGrimoire.Interp.argumentOf 4284519078145701958

MojoGrimoire.Interp.receiverOf 18132161919281251248

MojoGrimoire.Interp.heldArgument 2474429847631798190
```
