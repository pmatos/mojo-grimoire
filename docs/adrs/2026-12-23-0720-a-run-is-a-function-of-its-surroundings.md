# A run is a function of the program and what surrounds it

Status: accepted
Tier: direction; area: semantics

## Decision

What a program can read, its arguments, the variables of its environment,
standard input and the files below the directory where it runs, is an input of
the run: one value, `MojoGrimoire.Core.System`. The machine holds it, a
program can change it, and a run gives back what it left. With none given, a
program finds nothing. The human ruled on 2026-12-23 that the model reads
files, `input()` and arguments.

The operations of `System` are those that an operating system offers: open,
read, read a line, move, write and close by a number, and set a variable. The
library's functions and the C functions are both made of them. An error is a
number there, and each library function decides its own text.

What the surroundings do not say, such as a file outside the directory of the
run, is outside the subset. Code that runs at compile time has no surroundings,
so an operation there is outside the subset too.

The human revised this on 2026-12-29: a program may also call Python or
start another program, and the real ones answer it during the run
(ADR-2026-12-29-1407). Such a run is a function of the program, its surroundings
and those answers.

A probe states its input, and the compiler's program and the model find that
input and nothing else, each in an empty directory of its own.

## Why

A run stays deterministic, so it can be compared with a recorded result. `open`
and `with`, `getenv` and `setenv`, and the C functions that Lojok calls work on
the same files, positions and numbers, so that one can go on where another
stopped, as they can in Mojo.

## Rejected alternatives

The model asking the real system during a run: the semantics would no longer be
a function, and a recorded result would depend on the machine. The
revision of 2026-12-29 accepts that for Python and for other programs. A state for each
library, such as one for `open` and one for the C function `read`: the two share
positions and numbers. Files as texts: they hold bytes that are no text.
