# Current decisions: C functions

A page of [semantics.md](semantics.md). The rule is in
[tests/sweep/c-calls](../../tests/sweep/c-calls/README.md), and what each C
function does in [tests/sweep/c-functions](../../tests/sweep/c-functions/README.md)
(#1907).

- **A table defines each C function** that a program may call
  (`MojoGrimoire.Interp.runForeign`), and a program that calls another one is
  outside the subset. Rejected: calling the machine's own C library during a
  run, which would make a result depend on the machine, and proofs about a run
  impossible.
- **Where C does not define the result, the program is outside the subset**: a
  number narrower than C takes, too few arguments, a division by zero, a
  character that is no byte.
- **A C function is a function value** with a name that no source can write and
  a type with the conventions of C (`foreignName`). The parameters in that type
  are what the call at hand passes. So a call of a C function is a call of a
  value everywhere: the order of arguments, copies, deaths and loans need no
  rule of their own.
- **The kinds of what passes** are compared after every other check
  (`checkForeign`), over the bodies that the program reaches. `print` counts as
  a call of `write` and of `close`.
- **Files** are those of [the system of the run](semantics-input.md). A call on
  standard output or error is outside the subset, because what a program prints
  is a list of lines and no file.
- **`abi("C")` is part of a function's effects** (`Effect`), beside whether it
  raises: no function has both. It changes the type of the function and nothing
  that a run does.
