import VersoManual
import MojoGrimoire.Comptime.Apply
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations with arguments in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.boundTo MojoGrimoire.Comptime.constantWith MojoGrimoire.Comptime.libraryWith MojoGrimoire.Comptime.functionValue MojoGrimoire.Comptime.applied
*Rule: declarations with arguments in brackets.* `P[3, 4]` is a type, `f[3]` a
function, and `Twice[3]`, for `comptime Twice[n: Int] = 2 * n`, a value.

Brackets bind the parameters that are still open, and `_` leaves one open. As long
as one is, the result is the declaration with fewer parameters:
`P[3, _][4]` is `P[3, 4]`. `...` leaves open all that nothing else binds. A
parameter that the brackets do not mention takes its default value, which
may depend on open ones, and without one it is `arityMismatch`. So are arguments
for a declaration with nothing open. The value of a constant may not need the
constant itself, whatever the arguments (`recursiveStruct`).
:::

:::readable MojoGrimoire.Comptime.firstOf MojoGrimoire.Comptime.openCount MojoGrimoire.Comptime.candidates
*Definition: the order of overloads.* Of several functions with one name, those
whose arguments leave fewer parameters open come first: `f(x: P[3, 4])`, then
`f(x: P[3, _])`, then `f(x: P)`. `f(x: Set[_])` comes before `f(x: Set)`.
:::

```pins
MojoGrimoire.Comptime.boundTo 12014441116373052052

MojoGrimoire.Comptime.constantWith 4312194194974337174

MojoGrimoire.Comptime.libraryWith 10572330646489495236

MojoGrimoire.Comptime.functionValue 13921283171638293354

MojoGrimoire.Comptime.applied 10949275766339029034

MojoGrimoire.Comptime.firstOf 70696862025112287

MojoGrimoire.Comptime.candidates 9167521258445604909

MojoGrimoire.Comptime.openCount 6356096906821338975
```
