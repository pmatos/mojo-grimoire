# A run in which two threads race for a place stops with an error of the model's own

Status: accepted
Tier: direction; area: semantics

## Decision

- When two threads use one place, one of them writes, the two uses are not both
  atomic and nothing orders them, the run of the model stops with an error of
  its own. The error names the place and the two threads.
- This widens the exception that ADR-2026-12-23-0624 makes for memory that is
  gone. These two are the only errors that no fixed compiler has.
- A setting of the run, `--races`, reports a race and goes on.
- A run finds the races of the order that it takes. No race in one order does
  not mean that there is none in another.
- No program with a race enters the suite or the sweep. A generated program that
  has one is dropped, not counted as a disagreement.

The coordinator of the project's threads chose this on 2026-12-23. The human has
not ruled on it yet, and can change it.

## Why

The compiler gives such a program no meaning, and the probes show it: a plain
counter loses updates, and a loop that waits for a plain variable never ends at
one level of optimization and ends at another. There is no result to agree with.
Lojok, which the model must run unchanged, uses threads, and the first race is
where a mistake in it, or in the model, shows.

The compiler's own detector of races is the oracle for this rule: on random
programs with a mistake put in, the model finds the races that it finds.

## Rejected alternatives

- **Go on with the value of the order that the run takes.** The output looks like
  a result, though the compiler's program need not have it. It stays available
  as `--races`.
- **Every value that the memory could hold.** The model gives one result for one
  program and one input.
- **Exit 3**, outside the subset. The program is in the subset, and whether it
  races can depend on the input.
