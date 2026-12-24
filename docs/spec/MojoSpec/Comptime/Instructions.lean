import VersoManual
import MojoGrimoire.Comptime.Instructions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bodies that depend on types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.processorBody MojoGrimoire.Comptime.bytesOf
*Rule: the width of a vector.* `simd_width_of[T]()` is how many values of the
type `T` fit in a vector register of the processor, which has 16 bytes: 2 for
`Int` and `DType.float64`, 16 for `DType.uint8`, and 0 for a type of more than
16 bytes. `bit_width_of[T]()` is how many bits a value of `T` takes in memory, 8
for a `Bool`. The type must be `TrivialRegisterPassable`, or else no declaration
fits: `noMatchingInit`.

```
from std.sys import simd_width_of

comptime W = simd_width_of[DType.float64]()

def main():
    print(SIMD[DType.float64, W](1.5))  # [1.5, 1.5]
```

As the answer to any question about the build, it is a constant of which nothing
is known where a declaration is checked.
:::

:::readable MojoGrimoire.Comptime.intrinsicResult MojoGrimoire.Comptime.statementsOf
*Rule: a call of an instruction.* A call of `llvm_intrinsic` that is reached has
the body that the name of the instruction and the types of its arguments give.
Two instructions give no result and do nothing that a program can see:
`llvm.donothing`, and `llvm.x86.sse2.pause`, a hint for a loop that waits.
:::

:::readable MojoGrimoire.Comptime.needsProcessor
*Rule: no processor at compile time.* A computation of compile time may use the
instructions that every processor has, and not those of one processor, whose
names begin with `llvm.x86`: `failedEvaluation`.
:::

```pins

MojoGrimoire.Comptime.processorBody 17530259521551455056

MojoGrimoire.Comptime.bytesOf 7927292698931009644

MojoGrimoire.Comptime.intrinsicResult 12825588645165697267

MojoGrimoire.Comptime.statementsOf 1378295043295008210

MojoGrimoire.Comptime.needsProcessor 5499859963599970797
```
