# Feature: programs with several threads

The feature of #2069
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). It is
about programs that run several threads at once and speak to each other through
atomics and memory, as the Lojok checker does with `-j N`. It builds on how a
thread is started ([c-functions](../c-functions/README.md), points 10 and 11)
and on `Atomic` in one thread ([atomics](../atomics/README.md)).

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that a run is some order of the steps of its threads, each
thread's own steps in their order, and each step seen by all threads at once.
The probes confirmed it for programs with no data race whose atomics have the
default order.

1. **Threads.** `pthread_create(tid, 0, f, x)` starts a thread that runs
   `f(x)`, and goes on at once. The threads then take their steps in any order.
   A thread can start others (`nested`), and any thread can join any other,
   also one that has ended (`join_ended`, `join_other`, `join_from_sibling`).
   - `pthread_join(tid, to)` waits until the thread has ended, and stores its
     result at `to`, unless that is 0. All that the thread did comes before
     all that follows the join, so memory that it wrote can be read
     (`write_then_join`, `parts`).
   - What a thread's starter did before the start, the thread sees
     (`read_before_start`).
   - Threads run at the same time as others that are not joined
     (`orphan_goes_on`).
2. **Values** belong to no thread. A value dies where its owner's scope says,
   in the thread that runs that code (`locals_die_in_thread`,
   `arg_dies_in_main`, `take_from_list`). The count of an `ArcPointer` is
   atomic, and the last owner destroys the value, whichever thread it is in
   (`arc_counts`, `arc_last_in_thread`). The end of a value is a write to its
   place, so nothing orders it before what another thread still reads there,
   unless point 4 does. `main` therefore names a shared value again after the
   last join (`_ = s.data` in `pass_back`). An error stays in its thread, which
   must catch it, because a function `abi("C")` cannot raise (`raise_inside`).
3. **Atomics.** Each operation of an `Atomic` is one step, so none is lost:
   counters, `max`, `min`, `compare_exchange` and `Atomic[T].fetch_add(p, v)`
   on a pointer give what the operations give one after another, in any order
   (`count_*`, `maxmin`, `on_pointer`), and of several `compare_exchange` from
   the same value one succeeds (`cx_one_wins`). So a shared counter gives each
   number to one thread (`tickets`, `pool_struct`).
4. **Handing over.** When a thread reads the value that another one stored in
   an `Atomic`, it also sees all that the other did before the store
   (`pass_value`, `pass_back`, `pingpong`, `ring`, `barrier`, `spinlock`,
   `frontier`). This holds
   - for the default order, `sequential`;
   - for a store with `release` read by a load with `acquire`
     (`release_acquire`), and for `acquire_release` (`acq_rel_counter`);
   - for `relaxed` with a `fence` of `release` before the store and one of
     `acquire` after the load (`fences`).

   `relaxed` alone promises only that the operation is one step
   (`count_relaxed`, `atomic_uint32`). Memory beside it may be touched at the
   same time: neighbouring bytes, fields and elements are places of their own
   (`neighbours`, `neighbour_fields`). That holds
   - in new memory from `malloc`, `calloc` or `mmap`, whichever thread uses it first (`fresh_*`), also for a
     `String` that is put among numbers (`texts_among_words`);
   - for the fields and elements of a value that a pointer finds in the bytes of numbers
     (`fields_among_words`, `elements_among_words`);
   - for a list and its address: `Int(Pointer(to=xs[0]))` only reads `xs` (`element_address*`).
5. **Waiting.** A loop that reads an `Atomic` sees a store of another thread
   after some time, with a `sleep` in it or without (`pass_value`,
   `sleep_zero`). `sleep(t)` and `nanosleep` hold back only the thread that
   calls them, for at least `t`; the others go on (`sleep_order`,
   `sleep_lets_others_go`, `both_sleep`).
6. **Printing.** The text of one `print` is not broken by that of another
   thread (`print_same_lines`, `print_same_many_parts`), up to a few thousand
   bytes. What two threads print has the order of their steps
   (`print_handed_over`).
7. **The end.** When `main` returns, raises an error, or any thread calls
   `exit`, the program ends and the other threads are cut off where they are.
   They print nothing more, and none of their values is destroyed
   (`main_ends_first`, `main_ends_no_destroy`, `main_raises`,
   `main_returns_early`, `main_ends_spin`, `exit_*`).

## Predictions

The `random_*` programs have two to four threads, `main` included, which all
count at once and then take 8 to 26 turns in a random order, handed over by an
atomic. In a turn a thread reads and changes shared lists, prints, uses atomics
or sleeps. A script that applies points 1 to 6 gave the output of 45 of 45 such
programs, each run five times at `-O3` and five times at `-O0`. The probes are
20 of them.

## Not recorded

- **Data races.** Two threads that touch the same place at the same time, one
  of them writing, with nothing of point 4 between them, give no fixed result.
  - Two threads that each add 1 to a plain variable 3,000,000 times gave
    6,000,000, 5,843,984 or 3,000,000.
  - A loop that waits for a plain variable ends at `-O0` and never at `-O3`.
- **Old values.** With `relaxed`, two threads that each store to one atomic and
  then read the other's both read the old value in 2 to 5% of 200,000 rounds.
  No order of the steps gives that. With `sequential` it never happened
  (`sequential_no_old_values`).
- Results that depend on the order, such as which thread gets which number. A
  text of 9 KB in one `print` was broken by another thread in 6 to 38% of the
  cases.
- **A place held by a `mut` argument.** While a method with `mut self` runs, a
  write to a field of `self` through an address is lost at `-O3`, from the same
  thread too. It belongs to memory with addresses (#1903).
- A thread that uses a variable of `main` after `main` has returned.
- A thread function that starts a thread with itself through a parameter of
  type `def(Int) abi("C") thin -> Int` is rejected, "function instantiation in
  parameter domain that recursively requires itself". That is about function
  values, not threads.
- Locks, `pthread_detach`, `pthread_exit` and `parallelize`.

## Status

All steps of the loop are done. The threads of the model take turns
([semantics-threads.md](../../../docs/decisions/semantics-threads.md)). It
agrees with every probe but three. Two threads that use two parts of one number, such as the two halves of an
`Int64` through pointers to `Int32`, do not race (point 4), but the model marks the whole number and
stops (`bytes_of_a_number`, `halves_of_a_number`, `atomic_half_of_a_number`; #2501).

Random programs without a race: 150 of 150 agree in each of four orders of
turns. Random programs with a mistake put in, such as an atomic operation made
plain or an ordering made weaker: on 142 of them the model finds every race that
`mojo build --sanitize thread` finds, in four orders of turns or, for two of the
programs, in more. In 9 programs it finds a race that the compiler's detector
did not see in three runs. More runs have shown 3 of them.
