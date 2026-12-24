# Feature: BinaryHeap

The probes and the rule of `BinaryHeap`, a part of #2061
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). Its
other folders are listed in [deque](../deque/README.md).

In one sentence: a heap is a list whose greatest element is first, and which
comparisons and moves happen follows from the usual steps up and down the
tree, going down to a leaf before going up again.

## Rule

1. `BinaryHeap[T]()` and `BinaryHeap[T](capacity=n)` are empty; elements as
   arguments and literals fit nothing (`bh_args`, `bh_literal`). `T` must be
   `Comparable`, `Copyable` and `Deinitable` (`bh_nocmp`). `<` of `T` is all
   it asks, so a type that turns `<` round gives the least first
   (`ow_bh_min`).
2. `push(x)` appends `x` to the list, which grows as a list does, then takes
   it up: `x` is moved out, and while the parent `p` of the free place is
   `p < x`, `p` moves down, in two moves; then `x` moves in (`bh_moves*`,
   `bh_calls`).
3. `pop()` takes the last element off the list. If others are left, it
   changes places with the first in three moves. It then goes down to a leaf:
   at each step the greater child moves up, in two moves, the right one unless
   `right < left`; from the leaf it goes up by point 2. What was first moves
   out once more, to the caller (`bh_moves*`, `ow_bh_pop3`, `ow_bh_dup`).
4. `peek()` is a reference that cannot be written (`bh_peek_write`,
   `ow_bh_ref_peek`). On an empty heap `pop` and `peek` stop the program
   (`bh_empty_*`).
5. `len`, `clear`, `copy` and a move work as for a list (`bh_clear`,
   `bh_copy`, `bh_move`). There is no `print`, truth value, loop or implicit
   copy (`bh_print`, `bh_bool`, `bh_iter`, `bh_copy_implicit`).

Tested on 200 random programs over elements that print their comparisons,
moves, copies and deaths, all as predicted; 12 are `random_*`. `bh_push`,
`bh_own`, `bh_string`, `bh_tuple`, `bh_unused`, `ow_bh_one`, `ow_bh_two` and
`ow_bh_heapsort` are plain uses.
