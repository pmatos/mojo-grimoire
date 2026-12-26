import VersoManual
import MojoGrimoire.Core.ArrayParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.ArrayParts` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Repeated arrays: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.repeatName MojoGrimoire.Core.repeatLength?
*Definition: the length of a repeated array.* The type of `a^.repeat[k]()` has the number of all its elements, so the
call is written with that number in its name, `repeat[m]`, once $`k` is known.
:::

```pins
MojoGrimoire.Core.repeatName 10570522522431058389

MojoGrimoire.Core.repeatLength? 8385205061606852510
```
