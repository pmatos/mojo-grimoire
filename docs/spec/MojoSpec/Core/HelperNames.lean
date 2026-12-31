import VersoManual
import MojoGrimoire.Core.HelperNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names that test and measure: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.suiteNames MojoGrimoire.Core.heldBackFunctions MojoGrimoire.Core.heldInstruction MojoGrimoire.Core.measuringNames MojoGrimoire.Core.benchNames MojoGrimoire.Core.benchmarkNames MojoGrimoire.Core.helperNames
*Definition: the names for tests and measurements.* These are the types of
`std.testing` that run tests and report on them, `assert_raises`, the
functions of `std.benchmark` that hold a value back, and `run` and `Bench` of
`std.benchmark` with the types that they use. A text in the language
declares each of them in a program that imports it. A function that holds a value back
calls another one, `heldInstruction`, that stands for its instruction of the machine.
:::

:::readable MojoGrimoire.Core.smallNames MojoGrimoire.Core.randomNames MojoGrimoire.Core.spinLockNames MojoGrimoire.Core.mutexNames
*Definition: the small names of the library.* These are functions, types and
constants of the library that a file must import, each with the module that has
it. The exceptions are `debug_assert`, `breakpoint`, `InlineLevel` and `CallingConvention`, which every file has. `Ordering`, `PrefetchOptions`, `StackTrace`, `time_function` and the types of locks are among them.
:::

```pins
MojoGrimoire.Core.heldInstruction 9379448079759760238

MojoGrimoire.Core.suiteNames 9376817049448738422

MojoGrimoire.Core.heldBackFunctions 13097653450866502685

MojoGrimoire.Core.measuringNames 1789461072712142969

MojoGrimoire.Core.benchNames 733767540138240621

MojoGrimoire.Core.benchmarkNames 5860060219854556419

MojoGrimoire.Core.helperNames 247800102771983521

MojoGrimoire.Core.smallNames 4613475364035385295

MojoGrimoire.Core.randomNames 15760067022717212552

MojoGrimoire.Core.spinLockNames 17779219384219612060

MojoGrimoire.Core.mutexNames 14282604903923684181
```
