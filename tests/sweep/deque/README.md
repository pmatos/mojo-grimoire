# Feature: Deque

The probes and the rule of `Deque`, a part of #2061
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). Its
other folders are [counter](../counter/README.md),
[binary-heap](../binary-heap/README.md),
[linked-list](../linked-list/README.md) and [bitset](../bitset/README.md).

In one sentence: a deque is a ring of places, a power of two of them, which
doubles when it is full and halves when it is a quarter full; everything a
program can see beyond the elements comes from which elements that moves.

## Rule

### Making one

1. `Deque(a, b)`, `Deque[T](a, b)`, a list literal and `Deque[T]()` hold the
   given elements, each moved in once (`dq_args*`, `dq_infer*`,
   `dq_literal*`). `elements=` takes a list and extends an empty deque with
   it (`dq_elements*`); a literal there finds no type (`dq_elements_lit`).
   `capacity=`, `min_capacity=` and `maxlen=` stand after `*`.
2. **The ring** has `cap` places. `cap` starts as the next power of two that
   is at least `capacity`, 64 if that is not given or not positive (`cp_*`,
   `dq_cap*`). It never shrinks below the same of `min_capacity`, but it may
   start below that (`cp_neg_min`). With
   `maxlen=m`, `m > 0`, it is at most the next power of two that is at least
   `m + 1`. `maxlen` of 0 or less means no limit (`dq_maxlen_zero`,
   `cp_neg_maxlen`).

### Adding

3. `append(x)`: if the deque holds `maxlen` elements, the first one is
   destroyed. Then `x` moves in behind the last. If the ring is now full, it
   **doubles**: all elements move once, first to last (`dq_append_MV`,
   `dq_grow_wrapped`, `dq_maxlen*`). `appendleft(x)` is the mirror image, but
   doubling still goes from first to last.
4. `extend(xs)` takes a `List`, not a deque (`dq_extend*`). Elements that
   `maxlen` pushes out are destroyed first: those of the deque, then those of
   `xs` itself, which move twice before they die. The ring then grows, once,
   to hold all with one place left. Each element of `xs` that stays moves
   three times. `extendleft` is the same at the other end, so `xs` ends up
   reversed (`ow_dq_ext*`).
5. `insert(i, x)` at `maxlen` raises "IndexError: Deque is already at its
   maximum size". A negative `i`, or one above the length, stops the program.
   Otherwise it makes room by moving the elements before `i`
   one place forward if `i` is at most half of the length, else those from
   `i` on one place back; then `x` moves in, then point 3 doubles
   (`dq_insert*`, `ow_dq_insert_full`).

### Taking out

6. `pop()` and `popleft()` move the element out, **shrink**, and move it once
   more, to the caller. Shrinking halves the ring if `cap` is above its
   minimum, `shrink=False` was not given and at most a quarter is in use; all
   elements move once (`dq_pop_*`, `dq_popleft_shrink`, `dq_noshrink`). On an
   empty deque both raise "IndexError: Deque is empty", as do `peek()` and
   `peekleft()`, which give a copy (`dq_pop_empty`, `dq_peek`).
7. `remove(x)` finds the first equal element, destroys it, closes the gap
   from the nearer end, one move for each element, and shrinks; if there is
   none it raises "ValueError: Given element is not in deque"
   (`dq_remove*`, `ow_dq_remove_*`). `index(x)` and `count(x)` compare from
   the front (`dq_index*`, `dq_in_calls`).
8. `clear()` destroys the elements in order and goes back to the minimum
   capacity (`dq_clear`, `cp_clear`).
9. `reverse()` swaps the two ends, three moves for each pair. `rotate(n)`
   takes `|n|` steps, each one move of the last element to the front, or the
   first to the back if `n` is negative; `n` is not reduced first
   (`dq_reverse`, `ow_dq_reverse4`, `dq_rotate*`, `ow_dq_rot2`).

### As a value

10. `d[i]` is a reference, valid until `d` changes (`dq_idx`, `dq_ref_*`,
    `dq_ord`). A negative constant index is an error at compile time; another
    one that is out of range stops the program (`dq_idx_*`).
11. A copy copies the elements in order and keeps `cap`, `maxlen` and the
    minimum (`dq_copy`, `cp_copy_keeps`, `ow_dq_copy_cap`,
    `ow_dq_maxlen_keep`). It is never implicit. `d + e` copies `d`, then
    copies each element of `e` and moves it in, by point 3; `d * n` and the
    in-place forms do the same with copies of `d` (`dq_add*`, `dq_mul_MV`,
    `cp_imul`, `cp_iadd`, `cp_maxlen_*`, `ow_dq_neg_mul`).
12. Loops, `reversed`, `in`, `==`, `print`, `repr` and `for var x in d^` work
    as for a list, whatever the ring looks like (`dq_iter*`, `dq_reversed`,
    `dq_eq`, `cp_eq_caps`, `dq_print*`). There is no `<`, slice or
    `sort` (`dq_lt`, `dq_slice`, `dq_sort`).

Points 2 to 11 were tested on 360 random programs over elements that print
their moves, copies and deaths; all printed what a program that applies the
points predicts. 25 are `random_*`.

13. `d^.deinit_with(f)` gives each element to `f` in order, without a move, by
    position only; a `lambda` there needs no type (`dq_deinit_with`,
    `mo_e_dq*`). `hash(d)` is that of a list of the elements (`dq_hash`,
    `mo_e_hash*`).
14. `ref r = d.peek()` binds the copy, also of an `Int`: what raises gives its
    result in memory (`mo_e_refdq*`, `mo_r_*`; the rule is in
    [transfers](../transfers/README.md), `mo_s_*`).

## Left out

- `rotate` on an empty deque of elements with a move of their own: it moves
  elements that were never there. Reported as `issue-2061-rotate-empty`.
  With `Int` nothing shows (`dq_rotate_empty`).

## Probes

`dq_*`: one operation each; `cp_*`: what the capacity does; `ow_dq_*`: more
moves and deaths.
