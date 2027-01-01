import VersoManual
import MojoGrimoire.Comptime.PackTargets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What takes the arguments of several types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.nameTargets MojoGrimoire.Comptime.isMade MojoGrimoire.Comptime.methodTargets MojoGrimoire.Comptime.writtenArgs
*Definition: what takes `*a`.* In `g(*a)`, any declaration named `g` that has a
parameter for any number of arguments may take `*a`; `print`, `String` and
`write` write each argument. A C function takes them too, and borrows each one.
:::

:::readable MojoGrimoire.Comptime.valueTarget? MojoGrimoire.Comptime.spreadArgs
*Rule: a pack given on to a function value.* `g(*a)` calls a `g` of the type `def(*a: *Ts) thin -> Int` with each
argument in its place. Any other arguments there do not fit, because the body cannot tell how many
parameters `g` has.
:::

```pins
MojoGrimoire.Comptime.nameTargets 14250238993217157912

MojoGrimoire.Comptime.isMade 7021871328508285679

MojoGrimoire.Comptime.methodTargets 6851787726457256612

MojoGrimoire.Comptime.writtenArgs 16502621183559810541

MojoGrimoire.Comptime.valueTarget? 4532817456075093859

MojoGrimoire.Comptime.spreadArgs 5580689514762811244
```
