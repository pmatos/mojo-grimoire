# Current decisions: questions about the build

This page continues [semantics.md](semantics.md) with `is_defined` and its
relatives, `CompilationTarget`, and the calls that run instructions of the
machine (#1947). The rule and its probes are in
[tests/sweep/build-questions](../../tests/sweep/build-questions/README.md).

## One build

A program can ask for which machine it is built, so the model must be a build
for some machine. It has no `-D` flags, and is for Linux on a plain x86-64
processor. That processor has none of the extensions a program asks about, so
the portable branches run, and the model needs no vector instruction. It is a
real build, `mojo build --target-cpu x86-64`, not a machine of our own making.

The scripts build a program that names `CompilationTarget` or `simd_width_of`
with that flag (`target_flags` in `scripts/conformance_compiler.py`), and any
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

`inlined_assembly` and `llvm_intrinsic` take any number of arguments, which a
declaration of the model cannot say yet (#1917). There is one declaration for
each number that the file uses. Their body stops the pass as outside the subset
when a run needs it (`MojoGrimoire.Comptime.addTask`), so that no claim is made
about what an instruction does. The one exception is the instruction that calls
the system, which has the meaning of
[a call of the system](semantics-c-functions.md).

## What waits

- `get_defined_string` needs a value of the type `StaticString` (#1820).
- `get_defined_dtype` and `simd_width_of` need a `DType` as a value (#1813).
- `platform_map` needs an `Optional` as a parameter.
- A static method called through a value, `CompilationTarget().is_linux()`.
- The number of processors and the optimization level depend on more than the
  build that the model is.
