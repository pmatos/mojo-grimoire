# Current decisions: questions about the build

This page continues [semantics.md](semantics.md) with `is_defined` and its
relatives, `CompilationTarget`, and the calls that run instructions of the
machine (#1947). The rule and its probes are in
[tests/sweep/build-questions](../../tests/sweep/build-questions/README.md).

## One build

A program can ask for which machine it is built, so the model must be a build
for some machine. It has no `-D` flags, and is for Linux on a plain x86-64
processor. That processor has none of the extensions a program asks about, so
the portable branches run, and the model needs no instruction beyond those of
every x86-64 processor. It is a
real build, `mojo build --target-cpu x86-64`, not a machine of our own making.

The scripts build a program that names `CompilationTarget` or asks for the width
of a register, `simd_width_of`, `simd_byte_width` or `simd_bit_width`, with that
flag (`target_flags` in `scripts/conformance_compiler.py`), and any
other program as before. So the recorded results do not depend on the machine
that records them. Only the text of the main file is looked at, not that of
the files it imports.

Rejected: the processor at hand, whose answers change from one machine to the
next; and the flag on every build, which would call for recording the whole
suite again though no other program can tell the difference.

## Declarations, not constants

The rule says that each question is an ordinary function whose answer is fixed
for the build. So the model declares each as a text in the language
(`MojoGrimoire.Parse.buildSource`), which `withBuildSources` adds to a program
that imports it, before `MojoGrimoire.Comptime.expand` runs. That the answer is
a constant but proves nothing then follows from how `expand` treats the result
of any function.

Rejected: constants in the pass itself, which would have to say again when
their value is not known.

`inlined_assembly` and `llvm_intrinsic` take any number of arguments. There is
one declaration for each number that the file uses, as these texts were written
before the model had `*xs`.

## Bodies written when they are needed

`simd_width_of[T]()` depends on the layout of `T`, and `llvm_intrinsic[name, R]`
on a name. No declaration in the language can say either for all values. So the
declaration that is checked says nothing of the result, and the body is written
for each set of values that a run needs
(`MojoGrimoire.Comptime.processorBody`), where the types are known. An
instruction gets ordinary code for what it computes
(`MojoGrimoire.Parse.intrinsicSource`), after the rule in
[tests/sweep/instructions](../../tests/sweep/instructions/README.md). The checks
and the interpreter see nothing new. One that is not in that list stops
the pass as outside the subset, so that no claim is made about what it does. So
does every `inlined_assembly` but for the instruction that calls the system,
which has the meaning of [a call of the system](semantics-c-functions.md).

Rejected: instructions as primitives of the core calculus, since each would add a
case to every proof about it.

`_RegisterPackType[A, B]` is a struct of the library with two fields. Its parts
are read by methods, since `r[0]` is a value and no place. The model has it for
two parts only: no instruction in the list gives another number.

## What waits

- A function of several forms as a constant, `comptime w = simd_width_of` (`w_assign`, #1597).
- Instructions that a plain processor lacks.
- A static method called through a value, `CompilationTarget().is_linux()`.
- The optimization level depends on more than the build that the model is.

The number of processors is a question to the machine at run time, as the time
is. The model's machine has one, so a program that prints the number may print
another one elsewhere. Rejected: a stop outside the subset, since programs only
ask how many threads to start.

## Small names of the library

`debug_assert`, `global_constant`, `source_location` and their like (#2079,
[tests/sweep/library-names](../../tests/sweep/library-names/README.md)) take the
same way: `smallSource` declares each as a text in the language.

- `platform_map` and `get_function_name` take all that they need in brackets, so
  `smallCalls` puts an expression in the place of the call. A declaration would
  need a parameter whose type is another parameter.
- The limits of numbers, `FPUtils` and `Endian` (`NumericSource`) are declarations
  with a `DType` as a parameter, so that a parameter of the program works in their
  brackets too. `Endian` is an `enum`, which is completed apart from those of the
  program (`completeCases`), since the program is completed before.
- `std.base64` (`BaseSource`, #2511, [its rule](../../tests/sweep/base64/README.md)) is four
  such texts. `b64encode` calls a `heldInstruction` for each group of bytes, since the
  compiler cannot evaluate it at compile time. `b64decode` stops at an `=` in silence, as the
  pin does; both are [drafts of bugs](../conformance/compiler-bugs/issue-2511-padding.json).
- The functions of `std.sys.intrinsics` for lanes of memory, its hints and the types of the options
  of `prefetch` (`VectorMemorySource`, #2512, [their rule](../../tests/sweep/vector-memory/README.md))
  are texts too. A load or a store is a loop over the lanes, which calls a `heldInstruction`
  when there is more than one, since the compiler has no such instruction at compile time. A false
  `assume` is outside the subset, as it has no defined result.
- `iota`, `FastDiv` and the other number helpers (`NumberHelperSource`, #2513,
  [their rule](../../tests/sweep/number-helpers/README.md)) are texts too. In memory `iota` counts in blocks as long as a
  vector register, which shows where floating-point numbers are no longer exact, so its text has the registers
  of the plain processor. `FastDiv` has the wrong quotients of the pin for 8 and 16 bits.
- `x.as_bytes[endian=e]()` and `T.from_bytes[endian=e](bs)` are operations on
  vectors. The order is a number in the operation's name, which compile-time code
  works out when it is a parameter (`byteOrderCallee`).
- What a program does with a failed `debug_assert`, or with the path of its own
  file, depends on where the file is. It is outside the subset.
- `global_constant[c]()` is a hidden variable of the block that asks for it.
  Rejected: a variable of the whole program, which the model does not have. A
  function that returns the reference is outside until it does.
- Which module offers which name is a table read from the library's files, not a
  rule. A new pin needs a new one.
- `Logger` (#2048, [tests/sweep/logger](../../tests/sweep/logger/README.md)) has one
  method for each level, which takes any number of values as the library's does,
  writes the message into a text and prints that. A place in a message is
  outside the subset.
- `std.random` (#2048, [tests/sweep/random](../../tests/sweep/random/README.md)) draws
  from a state that is part of what surrounds the run (`SharedRandom`), since no
  text in the language can hold a variable of the whole program. Only the block
  function is Lean; what is made of its words is text. The functions that fill
  elements are generic over the type of a number, so no list of types is needed.
- The sine of a `Float32` is computed by the steps of the C library's own
  (`Core/SingleSine`), in exact arithmetic with a rounding after each. A result
  that depends on whether a processor fuses two steps is outside the subset. The
  digits of the normal random numbers need them.
- The functions of `std.os.path` that work on the text of a path (#2048,
  [tests/sweep/paths](../../tests/sweep/paths/README.md)) are Lean functions on
  texts (`Core/PathText`), behind hidden calls: each is one rule about a text,
  which a loop in the language would hide.
