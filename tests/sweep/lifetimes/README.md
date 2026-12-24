# Calls that never return, and values that go in silence

Two parts of the feature *when a value is destroyed* (#1592), whose rule is
in [destruction](../destruction/README.md). They matter to a program that
reaches a value through its address, which keeps nothing alive
([allocations](../allocations/README.md), #1822): it must know until when the
value is there.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **A call that never returns uses every variable.** `exit(…)`, and a call
   of a function declared `-> Never`, count as a last use of every variable
   that is in scope there and holds a value on every path that leads there.
   Nothing dies at the call: the program ends with those values in place
   (`ex_plain_exit_0`, `ex_exit_temp_1`).
   - So a variable that is last read before `if c: exit(0)` lives until after
     the test. If the call is not reached, it dies where the other path
     starts, by the rule on paths of [destruction](../destruction/README.md)
     (`ex_if_exit_before_*`). The same holds for a call that may raise, whose
     handler ends in `exit`: the variable dies right after that call returns,
     and a handler that goes on does not keep it (`ex_try_exit_*`,
     `ex_try_pass_*`, `ex_try_twice_*`), and for a loop that a call of `exit`
     can end (`ex_while_break_exit_*`).
   - What counts is what the compiler reads in this function. A call of a
     function that calls `exit` inside but is declared to return is an
     ordinary call (`ex_call_hides_exit_*`, `ex_raises_int_exit_*`,
     `ex_outer_try_*`). `raise`, `return` and a loop without end are no
     such use (`ex_try_raise_0`, `ex_try_abort_0`), nor is a call in dead code
     (`ex_const_true_*`).
   - A variable whose scope has ended, one that was moved on some path to the
     call, and one not given a value yet are not used (`ex_inner_scope_*`,
     `ex_moved_whole_else_*`, `ex_try_moved_*`, `ex_not_yet_*`).
   - The use is of the whole variable. A struct with a part moved out is not
     whole, so it is not used, and it must die there; it cannot, and the
     program is `partiallyDestroyed`, also when another path puts the part
     back (`ex_field_moved*`, `ex_nested_part_*`). In `__init__`, a `self`
     with fields still to be set is not used either: the fields that were set
     die before the call (`ex_init_1`), and once all are set they stay
     (`ex_init_2`). A `deinit self` stays (`ex_init_3`, `ex_consume_1`).
   - Several variables that die at one point after the test die in the usual
     order, the last made first (`ex_try_exit_two_0`).

2. **Every value dies by the same rule, whether or not its death shows.** A
   number, a struct of numbers, a `List[Int]` and a `String` stop being there
   at the point where a value whose `__deinit__` prints would die. Until then,
   a read through an address gives the value, and a write through it is seen
   by the next use of the name (`en_*`, `rn_*`). `_ = x` is such a use, as it
   is for any value (`en_*_discard`), and so is the call of rule 1
   (`en_*_exit`).

   After that point, the result of a read is not defined. In the random runs
   below, about half of such reads gave another value at -O3. They are not
   recorded. The human ruled on 2026-12-23 that the model ends such a run with
   an error of its own (ADR-2026-12-23-0624).

## Probes

- `ex_NAME_C`: a function called with `c = C`, where `exit` is reached for one
  `C` and not for the other. `T` prints `del N` when it dies, `use` borrows,
  `take` takes a `var` parameter, `may(1)` raises, and `quit` is a function
  declared `-> Never`. Those with structs of two `T` are in `exit_parts`.
- `en_TYPE_WAY`: a variable of each type, read or written through its address
  while it is there.
- `rx_N`: 60 random functions with calls that never return, each with an
  argument for which rule 1 changes the output.
- `rn_N`: 60 random functions that read and write numbers, lists, texts and
  structs of numbers through their addresses, while those are there.

The rules were tested on more random functions, not recorded here, each run
with 16 arguments: 1,080 of the first kind (17,280 runs), and 600 of the
second (at -O0, -O3 or both), with no difference where the rules define the
result. Without rule 1, 113 of 120 functions of the first kind are predicted
wrong.

## Status

Every probe is recorded, and the rule explains each result. The model has rule
1 ([exit](../exit/README.md) has more probes of it) but for three probes: a
temporary that is alive at the call dies there (`ex_exit_temp_1`), the fields
of a `self` that `__init__` has not filled yet stay (`ex_init_1`), and in `rx_4`
values that only the handler of a `try` uses die too late. The other probes in
`behind.json` need pointers.
