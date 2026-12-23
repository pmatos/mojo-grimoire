# A run that uses memory after its value has gone stops with an error of the model's own

Status: accepted
Tier: direction; area: semantics

## Decision

- A Mojo program can make a pointer from a number, and the compiler does not
  follow such a pointer. When the program reads or writes through it after the
  value there has died, was moved away or was freed, the run of the model
  stops with an error of its own. The error names the address and what was
  there.
- This is the one exception to the rule that the model never invents a
  behaviour that no fixed compiler would have (ADR-2026-11-15-1907). It
  covers only uses through an address. A place that the compiler follows
  keeps the rules it has.
- When a value goes is not invented: it is the rule of the recorded probes in
  `tests/sweep/destruction/` and `tests/sweep/lifetimes/`.
- No program that ends this way enters the suite or the sweep, since the
  compiler's result for it is not defined. A generated program that does is
  dropped, not counted as a disagreement.

The human ruled this on 2026-12-23: "Build it, stop on freed memory", when
choosing the design of memory with addresses (#1903).

## Why

The compiler prints whatever the memory holds: the old value at one level of
optimization, 0 or an unrelated number at another. No result is the right one
to follow, so the model cannot agree with the compiler here. Lojok, which the
model must run unchanged, uses such pointers in most of its files. An error at
the first wrong use shows a mistake in the program, or in the model's own rule
for when values die, where it happens. Any other answer would hide both.

## Rejected alternatives

- **Give the old value back**, as an unoptimized build often does. The run
  would go on with a result that the default build does not have.
- **Give any value**, as a set of possible results. The model gives one result
  for one program, and nothing could be compared.
- **Exit 3**, outside the subset. The program is in the subset: each of its
  statements has a meaning, and whether a use comes too late can depend on
  the input.
