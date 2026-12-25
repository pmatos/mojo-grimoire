import VersoManual
import MojoGrimoire.Parse.BuildSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Questions about the build" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.withBuildSources MojoGrimoire.Parse.buildLibrary MojoGrimoire.Parse.buildSource MojoGrimoire.Parse.standingFlags MojoGrimoire.Parse.isOneOf
*Rule: a question about the build is a call.* The names that a file imports from
`std.sys` are declared as functions of the program are. Each gives an answer
that is fixed for the build, so it may be called while the program is compiled
or while it runs:
```
from std.sys import is_defined

def main():
    comptime if is_defined["LOG"]():
        print("log")
    else:
        print("quiet")
```

The build of this semantics has no flags, so this program prints `quiet`.
`is_defined[A]()` holds only for the two flags that every build has.
`get_defined_int[A, d]()` and `get_defined_bool[A, d]()` give the default `d`,
which is `False` for a `Bool` when it is left out. A call of `get_defined_int`
without a default is an error where the program reaches it, as an assertion
that does not hold is. There is no GPU, so each question about one gives
`False`. `is_64bit()` holds and `is_32bit()` does not. `simd_byte_width()` is
16, the bytes of a vector register, and `simd_bit_width()` is 128.

*Note.* The answer is a constant, but nothing is known of it where the
declarations are checked, as of the result of any function. So it proves no
claim after `where`, and a variable that only a branch for Linux gives a value
may have none after it.
:::

:::readable MojoGrimoire.Parse.targetSource MojoGrimoire.Parse.processorFeatures
*Rule: `CompilationTarget`.* The program is built for Linux on a plain x86-64
processor. `is_linux()` and `is_x86()` hold, and the questions about other
systems and processors do not. The processor can do what every x86-64
processor can, and no more: `has_avx2()` and its like give `False`, and
`_has_feature[f]()` holds for the features in the list above. A name that is
no feature gives `False` too.
:::

:::readable MojoGrimoire.Parse.layoutQuestionSource
*Definition: questions about a type.* `simd_width_of` and `bit_width_of` take a
type or a member of `DType` in brackets, and may take a `CompilationTarget`
after it, which changes nothing, since there is only one.
:::

:::readable MojoGrimoire.Parse.packTypeSource
*Rule: two results of one instruction.* `_RegisterPackType[A, B]`, which
`std.sys.intrinsics` declares, holds a value of each of two types that are passed
in registers and copied bit by bit. Only an instruction makes one. `r[0]` and
`r[1]` read its parts, which cannot be changed: `immutablePlace`. It is no tuple:
it cannot be compared, printed or taken apart by `a, b = r`.
:::

:::readable MojoGrimoire.Parse.machineSource
*Rule: instructions of the machine.* `inlined_assembly[t, R, constraints=c](…)`
and `llvm_intrinsic[t, R](…)` take any number of arguments of any types and give
an `R`, which must be a type that is passed in registers and copied bit by bit.
A call is checked for its names and types like any other, wherever it stands,
but nothing is said of the texts `t` and `c`:
```
from std.sys import CompilationTarget, inlined_assembly

def twice(a: Int) -> Int:
    comptime if CompilationTarget.is_arm():
        return inlined_assembly["add x0, x0, x0", Int, constraints="=r,0"](a)
    else:
        return a + a
```

What a call of `inlined_assembly` does is outside this semantics, and so is a
call of `llvm_intrinsic` with a name that has no meaning here. A program that
holds one in a branch that is not chosen, or in a function that is never called,
has a meaning; one that reaches it has none here.
:::

:::readable MojoGrimoire.Parse.callCounts MojoGrimoire.Parse.methodCounts MojoGrimoire.Parse.argumentCount MojoGrimoire.Parse.withLogNames
*Definition: the calls of a file.* There is one declaration of these two
functions, and of each method of a `Logger`, for each number of arguments that
the file calls it with.
:::

:::readable MojoGrimoire.Parse.withConventionTexts
*Rule: a convention from its name.* `CallingConvention("C")`, with one of the four names of a
convention, is that convention.
:::

```pins
MojoGrimoire.Parse.withConventionTexts 9305546377608721434

MojoGrimoire.Parse.withBuildSources 8412982607136635407

MojoGrimoire.Parse.buildSource 15006416444451766883

MojoGrimoire.Parse.standingFlags 15195141770038442285

MojoGrimoire.Parse.isOneOf 1268511990097457953

MojoGrimoire.Parse.targetSource 8534287689197011326

MojoGrimoire.Parse.processorFeatures 1722448506145279184

MojoGrimoire.Parse.machineSource 16458982344007670980

MojoGrimoire.Parse.callCounts 10753585658833228658

MojoGrimoire.Parse.argumentCount 9258381618653035863

MojoGrimoire.Parse.buildLibrary 16809418102439937707

MojoGrimoire.Parse.methodCounts 9702337105849305654

MojoGrimoire.Parse.withLogNames 598952076430168654

MojoGrimoire.Parse.layoutQuestionSource 4677401879587936401

MojoGrimoire.Parse.packTypeSource 13258474456401888969
```
