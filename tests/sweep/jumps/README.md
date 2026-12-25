# Feature: marks and jumps

A feature of the rule loop (#1947)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`llvm.eh.sjlj.setjmp` and `llvm.eh.sjlj.longjmp`, which `llvm_intrinsic` runs, and
the two addresses that a program must keep for them, `llvm.frameaddress` and
`llvm.stacksave`. [Lojok](https://github.com/pmatos/lojok) leaves a deep
recursion this way. The other instructions are in
[instructions](../instructions/README.md).

In one sentence: a mark is what the run has left to do, and a jump does that again,
with everything in memory as the jump finds it.

## Rule

1. **The buffer** has five words. The program writes the address of the frame to the
   first and that of the stack to the third, in the function that sets the mark, and
   `setjmp` fills the second. The buffer can be part of a list (`one_level`),
   it can move (`moved_marks`), and the words can be kept and put
   back (`mark_kept_aside`).
2. **A mark gives 0** when it is set, and 1 each time that a jump leads to it
   (`one_level`, `plain_buffer`, `no_jump`). The run then goes on after the call of
   `setjmp`, in the function that called it.
3. **A jump never returns.** Not one of the functions between goes on (`recursion`),
   and no code after the jump runs (`plain_buffer`).
4. **Nothing is undone, and nothing ends.** What was written before the jump stays
   (`in_a_method`). The values of the functions that the jump leaves never end
   (`skipped_ends`). Those of the functions further out end as always
   (`caller_ends`).
5. **Several marks** are apart when their buffers are (`two_marks`), and a mark can
   be set again as often as a program likes (`in_a_loop`, `many_marks`). Each thread
   has its own (`two_threads`). An error can be raised after a jump
   (`raise_after_jump`).
6. **The addresses** of the frame and of the stack are not 0 and not equal, and are
   multiples of 8. Each is the same whenever one function asks for it
   (`addresses`, `same_addresses`). The end `.p0` of the two names can be left out
   (`frame_short_name`, `stack_short_name`), but `setjmp` has no longer name
   (`mark_longer_name`).
7. **Types are machine types.** `setjmp` takes a pointer, to whatever
   (`mark_of_bytes`), and gives an `Int32`. `longjmp` takes a pointer and gives
   nothing. `frameaddress` takes an `Int32`, and it and `stacksave` give a
   pointer. Anything else is an error with no class, where the call is reached
   (`mark_*`, `jump_*`, `frame_as_int`, `frame_level_int`).
8. **At compile time** none of the four runs: `failedEvaluation` (`comptime_*`).

## What has no answer

As in C, some programs have no single result, since the compiler does not know that
a call of `setjmp` returns twice. They are not recorded here:

- A variable that changes between the mark and the jump, and that the function with
  the mark reads after the jump. `-O0` shows the change and `-O3` may not. The same goes
  for memory that this function can see without a call.
- A jump to a mark whose function has returned.
- A jump that skips the end of a value, or a move, on which the code after the mark
  relies. The model stops there with an error of its own when it reads a value that has
  ended.

The model does what `-O0` does. It does not notice the second case. A
program that keeps the mark in a small function of its own, which does nothing
else after the jump, avoids all three.

## Status

The model follows the rule. `behind.json` has the errors of rule 7, which have no
class, and `assigned_by_call`: in `out = work()` the old value of `out` ends before
the call, so the model finds none after a jump out of `work`, while the compiler still finds
the old number.
