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

Only what the program does is an access. The machine also changes its own records: it gives new memory a
type at the first use, numbers the memory of a list whose address is asked for, and makes a place for a value among
bytes. The program finds the same as before, so these changes are not noted (`unnoted`). A part of a value that a
pointer finds in bytes counts as the bytes of that part (`Window.piecesAt`).

What the four orders of atomic operations and a fence hand from one thread to
another follows the rules of C++, which the probes confirm. The model gives a
`relaxed` read the newest value. The compiler can give an older one, so a program
that relies on more than `relaxed` promises can pass here.

## Locks

The rules come from the probes in [tests/sweep/locks](../../tests/sweep/locks/README.md)
and [tests/sweep/lock-guards](../../tests/sweep/lock-guards/README.md) (#2510).

- **The types are text.** `BlockingSpinLock`, `SpinWaiter`, `BlockingScopedLock`,
  `Mutex` and `LockGuard` are declarations in Mojo (`lockSource`), as the other small names
  of the library are. When a guard lets go is not a rule of locks: it follows from the
  rules of values, origins and operand order, so a program that gets it wrong shows a
  gap in one of these.
- **A mutex is a lock of C** (`runOnLock`). A thread that waits for one takes no turns.
  When no thread can go on, the run ends at once with "threads that wait for each other", which is
  outside the subset, because the compiled program does not end.
- **A lock of C is its 40 bytes** (`LockState`), with the numbers that the C library of Linux
  keeps there: whether it is taken, by whom, how often, and its kind. The model keeps nothing
  beside them, so a program may copy, clear or read a lock. A thread waits for the
  first number to be 0 (`Wait.lock`).
- **Each step says which numbers it reads and writes** (`LockStep`), as the instructions of that
  library do, and a race is judged by these. The sixth number, which only the kind 3 uses, depends on the clock, and the
  model gives a value that is possible (`looksAfter`). An unlock is noted before it hands on what the thread did, as for an
  atomic value, so the next owner may free the lock.
- **A spin lock is an atomic number**, whose field `counter` a program can store to. A thread
  that waits for it looks again and again, and sleeps in between, ten microseconds longer
  each time (`SpinWaiter.wait`). With equal sleeps, a thread that takes and frees the lock in a loop could
  hold it each time that the other one looks, for ever. A spin lock
  that is never free uses up the steps of the run, unless another thread ends the program.
- **The guard of a `var` parameter ends too late**, after the parameter, as the compiler has it
  ([a compiler bug](../conformance/compiler-bugs/issue-2510-var-parameter.json), as the human
  ruled on 2026-12-30). The guard then uses a mutex that is gone, which stops the run
  (ADR-2026-12-23-0624), until a PR of its own departs from the compiler here.
- **The parser knows the origins** of `LockGuard` and `BlockingScopedLock` from a table
  (`lockSlots`), since the text of the types is read apart from the file that imports them.
- **Neither a waiter nor a mutex can be made at compile time**, since both ask the system.

Rejected: a mutex on an atomic number, since a program that waits for ever would then
take all of its steps before it ends.
