# Current decisions: C functions

A page of [semantics.md](semantics.md). The rule is in
[tests/sweep/c-calls](../../tests/sweep/c-calls/README.md), and what each C
function does in [tests/sweep/c-functions](../../tests/sweep/c-functions/README.md)
(#1907). That of libraries which a program opens while it runs is in
[dynamic-libraries](../../tests/sweep/dynamic-libraries/README.md) and
[dynamic-calls](../../tests/sweep/dynamic-calls/README.md) (#2506).

- **A table defines each C function** that a program may call
  (`MojoGrimoire.Interp.runForeign`, `MojoGrimoire.Interp.memoryFunctions`), and a program that calls another one is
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
- **Files** are those of [the system of the run](semantics-input.md). The numbers 1
  and 2 are open files too (#2509), so `write`, `close`, `dup` and `dup2` work on them. A
  move in standard output or error is outside the subset, since what they are is not known.
- **A call of the system by the instruction `syscall`** has a table of its own
  (`MojoGrimoire.Interp.systemCall`), by the numbers of Linux on x86-64
  ([tests/sweep/system-calls](../../tests/sweep/system-calls/README.md)). The C
  functions `open`, `read`, `close`, `lseek`, `mmap`, `munmap`, `madvise`,
  `clock_gettime` and `getrusage` are the same operations with -1 for each error
  (`orMinusOne`), so files and memory have one meaning for both. A call that the
  table does not have is outside the subset. Rejected: reading the text of
  `inlined_assembly` as a program for the processor, of which this one
  instruction is what programs need.
- **Such a call is a call of a function value**, as one of a C function is. Its
  name holds the registers of the arguments (`systemCallName`), which the
  constraints give. `inlined_assembly` gets this body where its parameters are
  known (`systemCallBody?`), and with any other text it stays outside the subset
  once it is reached.
- **Threads take turns** ([threads](semantics-threads.md)), and a lock of
  `pthread_mutex_*` makes them wait ([locks](semantics-threads.md#locks)). `pthread_self`
  while there are several threads is outside the subset.
- **GMP's numbers and the results of threads lie outside the memory** of the
  program. A record of GMP holds a word that leads to the number (`hide`), so a
  program may copy the record as it may in C. Rejected: a table by the address
  of the record, which a copy would not find.
- **What depends on the machine has one fixed answer**: the clock advances as
  [the clock of the library](semantics-input.md) does, `getrusage` reports the
  addresses in use as memory, and `malloc_trim` gives 0.
- **A text for C is a pointer** to a type that no source can name
  (`foreignText`). So its origin, its loans and its end follow the rules of
  pointers.
- **`abi("C")` is part of a function's effects** (`Effect`), beside whether it
  raises: no function has both. It changes the type of the function and nothing
  that a run does.
- **`OwnedDLHandle` is a text in Mojo** (`MojoGrimoire.Parse.dynamicSource`) on five
  hidden functions, whose names start with `$library`. So its lifetimes, its
  origins and its errors need no rule of their own. The checks of `get_symbol` and of the handle that
  `borrow` gives cost ten times what the rest does, so only a program that names one of these has it.
- **A call by a name that is found while the program runs** is a call of the C function
  `*` (`addressedFunction`), whose first argument is the address. `callLibrary` finds what
  is there and calls it as any C function, or calls the function that the program
  exports. Nothing about such a call is known earlier, so `checkForeign` skips it.
- **Three libraries exist**: the program, `libc.so.6` and `libm.so.6`. Their names are
  tables (`MojoGrimoire.Core.SymbolsC`, `SymbolsCRest`, `SymbolsMath`), taken from the
  symbol tables of glibc 2.44. Whether the C library has a name and whether
  the model can call it are two questions: a call of a name in the tables that
  `runForeign` lacks is outside the subset. So is any other library that a system may have, a
  library of the user's own, and a name that only Mojo's run-time library may have.
- **`ld.so` reads `LD_LIBRARY_PATH` once**, at the start, so `System` keeps that value
  apart from the environment.
