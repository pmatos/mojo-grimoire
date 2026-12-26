import VersoManual
import MojoGrimoire.Interp.SystemCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The environment and the clock" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.systemResult MojoGrimoire.Interp.systemResult.waited MojoGrimoire.Interp.systemResult.slept MojoGrimoire.Interp.systemStep
*Definition: reading and changing the surroundings.* `getenv` gives the text of
a variable, or its default when there is none. `setenv` and `unsetenv` give
`True` unless the name cannot be that of a variable, and then they change
nothing. They see the variables that C keeps in the memory of the program as they are
at the time. The functions that read the clock give what it shows in nanoseconds,
and `perf_counter` in seconds. `sleep` waits, and not at all for 0 or less. A
wait for an infinite time or for no number has no meaning here, and neither has
any of these calls at compile time. Other threads run while one sleeps.
:::

```pins

MojoGrimoire.Interp.systemResult 14989791916946604965

MojoGrimoire.Interp.systemResult.slept 828038211649057411

MojoGrimoire.Interp.systemStep 1055949707746085267

MojoGrimoire.Interp.systemResult.waited 8755421004230969407
```
