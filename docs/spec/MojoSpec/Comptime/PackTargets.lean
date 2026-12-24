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
`write` write each argument.
:::

```pins
MojoGrimoire.Comptime.nameTargets 14250238993217157912

MojoGrimoire.Comptime.isMade 7021871328508285679

MojoGrimoire.Comptime.methodTargets 6851787726457256612

MojoGrimoire.Comptime.writtenArgs 16502621183559810541
```
