import VersoManual
import MojoGrimoire.Core.HelperNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names that test and measure: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.suiteNames MojoGrimoire.Core.heldBackFunctions MojoGrimoire.Core.heldInstruction MojoGrimoire.Core.heldFunctions MojoGrimoire.Core.measuringNames MojoGrimoire.Core.benchNames MojoGrimoire.Core.benchmarkNames MojoGrimoire.Core.strategyTypes MojoGrimoire.Core.propertyNames MojoGrimoire.Core.helperNames
*Definition: the names for tests and measurements.* These are the types of
`std.testing` that run tests and report on them, `assert_raises`, the
functions of `std.benchmark` that hold a value back, `run` and `Bench` of
`std.benchmark` with the types that they use, and the generator, the strategies and the
test of `std.testing.prop`. A text in the language
declares each of them in a program that imports it. A function that holds a value back
calls another one, `heldInstruction`, that stands for its instruction of the machine,
and so does `b64encode` for each group of letters that it writes.
:::

:::readable MojoGrimoire.Core.smallNames MojoGrimoire.Core.complexNames MojoGrimoire.Core.complexAbs MojoGrimoire.Core.complexStruct MojoGrimoire.Core.randomNames MojoGrimoire.Core.dynamicNames MojoGrimoire.Core.besideDynamic MojoGrimoire.Core.spinLockNames MojoGrimoire.Core.mutexNames MojoGrimoire.Core.baseNames
*Definition: the small names of the library.* These are functions, types and
constants of the library that a file must import, each with the module that has
it. The exceptions are `debug_assert`, `breakpoint`, `InlineLevel` and `CallingConvention`, which every file has. `Ordering`, `PrefetchOptions`, `StackTrace`, `time_function` and the types of locks are among them, and so are `OwnedDLHandle`, `RTLD` and `default_rtld` of `std.ffi`
and the four functions of `std.base64`.
What `OwnedDLHandle` is made of has names too, such as `_DLCallable` and `PathLike`. A program that does not import
one may declare it.
The names of `std.complex` are `ComplexSIMD`, `ComplexScalar`, `ComplexFloat32`, `ComplexFloat64`
and an `abs` of its own. A file that imports only some of them has the type under a name that no
program needs (`Name.unwritten`).
:::

```pins
MojoGrimoire.Core.heldFunctions 11002007986038679795

MojoGrimoire.Core.baseNames 16922907861320665503

MojoGrimoire.Core.propertyNames 16541485419291839481

MojoGrimoire.Core.strategyTypes 1176746762182000262

MojoGrimoire.Core.heldInstruction 9379448079759760238

MojoGrimoire.Core.suiteNames 9376817049448738422

MojoGrimoire.Core.heldBackFunctions 13097653450866502685

MojoGrimoire.Core.measuringNames 1789461072712142969

MojoGrimoire.Core.benchNames 733767540138240621

MojoGrimoire.Core.benchmarkNames 5860060219854556419

MojoGrimoire.Core.helperNames 2894340956065135839

MojoGrimoire.Core.smallNames 4782411466919348200

MojoGrimoire.Core.randomNames 15760067022717212552
MojoGrimoire.Core.complexNames 3011048659555635945

MojoGrimoire.Core.complexAbs 16055341150585916594

MojoGrimoire.Core.complexStruct 8753569935861287856

MojoGrimoire.Core.spinLockNames 17779219384219612060

MojoGrimoire.Core.mutexNames 14282604903923684181

MojoGrimoire.Core.dynamicNames 18037159886103881102

MojoGrimoire.Core.besideDynamic 11821791462013873981
```
