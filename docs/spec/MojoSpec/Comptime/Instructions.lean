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

:::readable MojoGrimoire.Comptime.takesMark MojoGrimoire.Comptime.misusesMark
*Rule: the types of marks and jumps.* A mark is set in, and a jump goes to, a buffer
at a pointer of any type. A mark gives an `Int32`, and a jump gives nothing. The
frame of the function itself has the number 0, an `Int32`, and its address
and that of the stack are pointers. A call with other types, or with the name of the type of the
pointer after that of the instruction, is a `violatedConstraint` where it is reached.
:::

:::readable MojoGrimoire.Comptime.needsProcessor
*Rule: no processor at compile time.* A computation of compile time may use the
instructions that every processor has, and not those of one processor, whose
names begin with `llvm.x86`: `failedEvaluation`. The instructions on the run itself,
which set marks and jump to them, do not work there either.
:::

```pins

MojoGrimoire.Comptime.processorBody 17760511831084215992

MojoGrimoire.Comptime.bytesOf 7927292698931009644

MojoGrimoire.Comptime.intrinsicResult 12195466524323925859

MojoGrimoire.Comptime.statementsOf 1378295043295008210

MojoGrimoire.Comptime.needsProcessor 12711030957646045487

MojoGrimoire.Comptime.takesMark 17768625326636230233

MojoGrimoire.Comptime.misusesMark 17151221068008772064
```
