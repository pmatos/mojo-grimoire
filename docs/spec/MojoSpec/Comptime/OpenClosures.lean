import VersoManual
import MojoGrimoire.Comptime.OpenClosures
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Closures with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isClosure MojoGrimoire.Comptime.isOpenClosure MojoGrimoire.Comptime.bracketsAfter? MojoGrimoire.Comptime.openClosure?
*Definition: the brackets of a call.* A closure may have parameters in brackets, and so may a value whose
type is a parameter that such a function type bounds. In `f[3](x)`, where `f` is one, the brackets give these.
In a call `f(x)` the arguments tell them.
:::

```pins
MojoGrimoire.Comptime.isClosure 2129297241568048782

MojoGrimoire.Comptime.isOpenClosure 9373120166327065458

MojoGrimoire.Comptime.bracketsAfter? 15068024812801677459

MojoGrimoire.Comptime.openClosure? 13410533825954336876
```
