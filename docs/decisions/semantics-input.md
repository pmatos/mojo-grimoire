# Current decisions: what a program finds around it

A page of [semantics.md](semantics.md).

What a program reads and changes outside its own values is one value of the
machine, `MojoGrimoire.Core.System`, with which a run starts
(ADR-2026-12-23-0720). The human ruled on 2026-12-23 that the model reads
files, `input()` and arguments. Rejected: asking the real system during a run,
which would make a result depend on the machine. The human revised this on
2026-12-29: Python and other programs that a run calls are the real ones
(ADR-2026-12-29-1407).

- **What it holds:** the arguments, the variables of the environment, the bytes
  of standard input, a clock, and the files and directories below the directory where the
  program runs. By default there is none of it but the program's own name.
- **The clock** starts at a fixed time and moves only when the program reads it,
  by a fixed step, or sleeps (#1906). So two runs print the same, and a loop
  that waits for some time to pass ends. The step is a choice, not a rule.
- **The operations** follow Linux: a descriptor is the lowest free number, each
  has a position of its own, and an error has the number that `errno` would
  have. On 1,500 random sequences, 56,280 operations, the results and the files
  left were those of Linux, except where the operation is outside the subset.
- **Links and names** (#2048, [tests/sweep/file-system](../../tests/sweep/file-system/README.md)):
  the directory of the run is called `/program`, and `/tmp` is empty, as a machine
  could have them. A link is a path that lookups follow. The files that are left at the
  end get their further names back; links and what is in `/tmp` stay in the
  model.
- **Devices:** `/dev/null` and `/dev/stdin` are there, by exactly these names. All that
  reads standard input shares one position, as with a pipe. `/dev/stdin` is what has the
  number 0 at that moment.
- **The numbers 0, 1 and 2 are ordinary** (#2509, [tests/sweep/file-descriptors](../../tests/sweep/file-descriptors/README.md)):
  `standardStreams` opens them for every run, and a program may close them or give the
  numbers to files. `outputOf` says which of the two outputs a number stands for now. What
  writes to an output goes through `sendBytes` or `writeText`, never to a fixed output.
- **Copies share an open file.** The entries of `System.opened` with one `share` have the
  position and the way to write in common. `System.changeOpen` changes them all.
- **A pipe is kept in pages** (`Core/Pipes.lean`), since that says when a write waits. A wait
  that nobody ends is outside the subset. A write to a pipe that nobody can read ends the
  program with the status 141 (`onSystem`).
- **Outside the subset:** a path that leads elsewhere, and a
  move in standard input or in a directory. The rights to a file are not checked.
- **At compile time** `Machine.system` is `none`, and an operation fails, which
  rejects the program (`failedEvaluation`). So does a call of a C function.
- **The library** gets its functions one by one. Each is made of these
  operations through `onSystem` and gives the text of its own errors.
- **The types of file descriptors** are texts in Mojo (`Parse/DescriptorSource.lean`). A
  program has only the ones that it needs (`descriptorTexts`). `BorrowedFileDescriptor[origin]`
  is an ordinary struct with an origin parameter, so the rules for views keep its owner alive.
- **What `print` writes to** is an argument in its place among the others: a value of the hidden
  type `Output[]`, made from `file` and `flush` (`printOutput?`). `TextLayout.output` says which
  one it is. Inference writes these calls, so `Comptime.reached` asks for them first (`inferredCalls`).
  `flush` that is no literal is an argument of its own there (`TextLayout.flush`).
- **The end of a run** writes through the numbers too (`Interp/AtEnd.lean`, `lastOutput`): an error that leaves `main` goes
  to 2 (`reported`), then come the functions of `atexit`, and then what C holds goes to 1, by the same `flushOutput` as during the run.
- **An empty optional descriptor is the number -1** (`Parse/Niches.lean`). Every member of such an `Optional` asks for the
  number when it runs, so a value that becomes -1 later is empty too. An address of an empty one finds the number:
  `fillEmpty` (`Interp/MissingValues.lean`) puts it there first. In a tuple, `nicheOf?` says which element counts.
- **`flush=True` makes a file append** from then on (`System.flushFile`), as the compiler does. The human ruled this a bug
  of the compiler on 2026-12-30: `flush=True` leaves the file alone. The model departs in a PR of its own, once the decision
  log has the entry ([issue-2509-print-flush-append](../conformance/compiler-bugs/issue-2509-print-flush-append.json)).
- **Files and outputs are writers** (#1821). `f.write(…)` on a file is one write
  of one text, whose failure changes nothing, as in Mojo, also in a function of any
  writer. A failure of `write_string` ends the program, which is outside the subset.
- **An output takes each piece at once.** It holds text, so the first
  bytes of a character wait in the surroundings (`System.unfinished`) for the others,
  and a run that ends before those come is outside the subset.
- **The command line** gives a program only what it names: `--root DIR`,
  `--stdin`, `--env NAME=TEXT` and the arguments after `--`
  (`MojoGrimoire.Driver.Surroundings`). Files that the run changed are written
  back when it ends, also after a run-time error.
- **A probe** states its input beside its program
  ([how](../../tests/conformance/README.md#programs-that-need-an-input)).
