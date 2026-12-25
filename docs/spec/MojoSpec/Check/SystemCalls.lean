import VersoManual
import MojoGrimoire.Check.SystemCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the environment and the clock" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.systemFunctionSig MojoGrimoire.Check.systemFunctionSig.taking MojoGrimoire.Check.wholeSleep
*Table: the environment and the clock.* `getenv` gives a `String`, and `setenv`
and `unsetenv` give a `Bool`. These own the name and the text that they take.
`perf_counter_ns` and `monotonic` give an `Int`, `global_perf_counter_ns` a
`UInt64`, and `perf_counter` a `Float64`. `sleep` has two declarations, one for an
`Int` and one for a `Float64`, and gives nothing. `argv` takes no argument and gives the
arguments of the program.
:::

:::readable MojoGrimoire.Check.systemCallee MojoGrimoire.Check.systemCall? MojoGrimoire.Check.systemSig
*Definition: the calls that stand for them.* A call of one of these functions
becomes a call of an operation on what surrounds the run. No program can name
such an operation.
:::

```pins

MojoGrimoire.Check.systemFunctionSig 11896948620255057458

MojoGrimoire.Check.systemFunctionSig.taking 16368816968193820797

MojoGrimoire.Check.wholeSleep 13383852911800917412

MojoGrimoire.Check.systemCallee 9546385840243335639

MojoGrimoire.Check.systemCall? 14617445238005851300

MojoGrimoire.Check.systemSig 14774185670576783314
```
