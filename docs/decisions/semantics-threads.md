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

## A data race stops the run

Two accesses to one place race when two threads make them, one of them writes,
they are not both atomic, and nothing says which comes first. The run stops with
an error of the model's own, which names the place and both threads
(ADR-2026-12-23-2355). With `--races` it writes the race to standard error and
goes on.

An access is to a place in the store and not to an address. The length of a list
and its elements are different places, and so are two elements. The end of a
value counts as a write. A place that no pointer leads to can be used only by
its own thread, so nothing is noted for it.

What the four orders of atomic operations and a fence hand from one thread to
another follows the rules of C++, which the probes confirm. The model gives a
`relaxed` read the newest value. The compiler can give an older one, so a program
that relies on more than `relaxed` promises can pass here.
