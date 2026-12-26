# Feature: LinkedList

The probes and the rule of `LinkedList`, a part of #2061
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). Its
other folders are listed in [deque](../deque/README.md).

In one sentence: every element lives in a node of its own, so elements never
move once they are in, and the moves a program sees are those into and out of
a node.

## Rule

1. `LinkedList(a, b)`, `LinkedList[T](a, b)`, a list literal and
   `LinkedList[T]()` move each element in once (`ll_args*`, `ll_infer`,
   `ll_literal`, `ll_empty`).
2. **In.** `append(x)` and `insert(i, x)` with `i > 0` move `x` once;
   `prepend(x)` and `insert(0, x)` move it twice (`ll_append_MV`,
   `ll_insert*`, `ow_ll_insert_calls`). `ll_append_MV` holds one of each.
3. **Out.** `pop()`, `pop(i)`, each step of `for var x in d^` and
   `d^.deinit_with(f)` move the element twice (`ll_pop`, `ow_ll_pop_mid`,
   `ll_iter_owned`, `ll_deinit_with`); `maybe_pop()` and `maybe_pop(i)` give
   an `Optional` and move three times (`ll_maybe_pop_MV`, `ow_ll_maybe_i`).
   An empty list raises "Pop on empty list." in `pop()` and gives nothing in
   `maybe_pop()` (`ll_pop_errors`, `ow_ll_maybe_none`).
4. **An index** counts from the front and must be from 0 to the last
   (`insert`: to the length). Any other stops the program, in `pop(i)`,
   `maybe_pop(i)`, `insert` and `get_nth` (`ll_*_oob`, `ll_*_neg`,
   `ll_maybe_pop`). The documentation says otherwise for the first two:
   negative counts from the end, and `maybe_pop` gives nothing. Others have
   reported it: `modular/modular#8042`, open.
5. A copy copies each element, then moves it into its node (`ll_copy`).
   `reverse()`, `extend(e^)`, which empties another linked list into this
   one, and moving the list move no element (`ll_reverse`, `ll_extend`,
   `ow_ll_move`). `clear()` and the end of the list destroy the elements from
   the front (`ll_clear`, `ll_deinit`).
   `hash(d)` is that of a list of the elements (`ll_hash`).
6. `d.get_nth(i)` is a reference, valid until `d` changes (`ll_get_nth`,
   `ll_ref_invalid`). There is no `d[i]`, `+` or implicit copy
   (`ll_subscript`, `ll_add`, `ll_copy_implicit`), and
   `reversed(d)` is rejected although `d.__reversed__()` works
   (`ll_reversed`, `ow_ll_reversed*`).
7. `in`, `count`, `index` and `==` compare from the front (`ll_count_index`,
   `ll_eq`, `ow_ll_eq_order`); `index` raises "ValueError: Given element is
   not in linked list". `print` and `repr` are those of a list with the name
   `LinkedList` (`ll_print_str`).

Tested on 160 random programs over elements that print their moves, copies
and deaths, all as predicted; 15 are `random_*`. `ll_iter`,
`ow_ll_iter_break`, `ow_ll_prepend_many`, `ow_ll_MO` and `ll_extend_list` (a
list literal as the argument) are plain uses.
