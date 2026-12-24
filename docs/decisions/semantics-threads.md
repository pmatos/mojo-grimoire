# Current decisions: semantics, programs with several threads

This page continues [semantics.md](semantics.md) with programs that start
threads through the C functions of the operating system (#2069). The rules
come from the probes in
[tests/sweep/threads](../../tests/sweep/threads/README.md).

## Threads take turns

One thread at a time does its steps. A turn ends before each step that another
thread can notice: an operation on an atomic value, a line of output, the start
of a thread, the end of the wait for one, and a sleep. A program without data
races cannot tell the difference, because what a thread writes between two such
steps reaches another thread only through one of them. A program with one
thread has no turns, and its run costs what it did before.

Which thread gets the next turn is an input of the run, part of what surrounds
it (ADR-2026-12-23-0720). So a run stays a function. The order is one of:

- in turn, which is the default;
- one that depends on a number, `--order N`, in which a sleep can also last
  longer than the program asks for;
- one that departs from the order in turn at given turns. `--orders N` runs a
  program in every order with at most `N` such departures, and shows each of its
  outputs once.

A probe whose output depends on the order is not recorded.

Rejected: a new thread that runs to its end when it is started, since such a
thread can wait for what `main` does later; and a turn that can end at every
step, since that is many times as slow and finds nothing more in a program
without data races.

## The order of an atomic operation

The model gives each read the newest value, whatever its ordering, and also a
`relaxed` one. The compiler can give an older one there, so a program that relies
on more than `relaxed` promises can pass here. For a program with a data race the
model gives the result of the order of turns that the run takes. The compiler
gives it no defined result.
