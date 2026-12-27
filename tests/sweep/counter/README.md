# Feature: Counter

The probes and the rule of `Counter`, a part of #2061
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). Its
other folders are listed in [deque](../deque/README.md).

In one sentence: `Counter[T]` is a `Dict[T, Int]` in which a missing key
counts 0, with operators that go through one side's keys, then the other's.

## Rule

`n(c, k)` is the count of `k` in `c`, 0 when `k` is missing. A count may be 0
or negative while its key is there.

### As a dictionary

1. `Counter[T](a, b, …)` counts its arguments, `Counter(xs)` the elements of
   a list, `Counter[T].fromkeys(xs, n)` gives each `n`. The arguments are
   keys: `Counter("abca")` counts one string, not its letters (`co_args`,
   `co_infer`, `co_list*`, `co_str*`, `co_fromkeys`). `Counter(x)` counts
   what a loop over a collection `x` gives: the elements of an array, a set, a
   deque, a linked list or a range, and the keys of a dictionary or a counter
   (`co_dict_arg`, `mo_f_c*`, `mo_q_q*`). An argument is copied implicitly, so
   two lists as keys are an error (`mo_f_c14`). `T` must be a key of a
   dictionary (`co_unkey`).
2. `c[k]` is `n(c, k)`, a copy, and adds nothing; `c[k] = n` and
   `c[k] += n` set it (`co_set`, `co_getmissing_noinsert`, `co_ref`). So do
   `len`, `in`, loops, `keys`, `values`, `items`, `clear`, `get`, `pop` and
   `popitem`, which are the dictionary's, with its order and its errors
   (`co_iter`, `co_in`, `co_get`, `co_pop`, `co_popitem`, `co_clear`,
   `co_owned_iter`). There is no `reversed` (`co_reversed`).
3. `c.total()` is the sum of the counts. `c.elements()` lists each key as
   often as it counts, in the order of the keys (`co_elements`).
4. `c.most_common(n)` gives the `n` greatest counts, greatest first, equal
   ones in the order of their keys; none if `n` is 0 or less (`co_most*`).
   `print` and `repr` write all pairs in that order: `{3: 2, 1: 1}` and
   `Counter[SIMD[DType.int, 1]]({Int(3): Int(2), Int(1): Int(1)})`
   (`co_print`).
5. An element of `most_common` and the result of `popitem` is a
   `CountTuple`: `t[0]` is the key and `t[1]` the count, each as a
   `Variant[T, Int]` ([variant](../variant/README.md)), so they print, but are
   no `Int`. The plain ones are `t._value` and `t._count`. It is not unpacked
   (`co_tuple_*`).

### Two counters

6. `c.update(d)` adds `n(d, k)` to `n(c, k)` for each `k` of `d`, in its order,
   `c.subtract(d)` subtracts it. New keys come last, and all counts stay
   (`co_update`).
7. The operators give a new counter. Its keys are those of `c` in their
   order, then those of `d` that `c` lacks (`ct_*`):

   | Operator | Count of `k` | Which `k` |
   |---|---|---|
   | `c + d` | `n(c, k) + n(d, k)` | counts above 0 |
   | `c - d` | `n(c, k) - n(d, k)` | counts above 0 |
   | `c \| d` | the greater | counts above 0 |
   | `c & d` | the less | every key of both, also at 0 and below |

   `+c` keeps the counts above 0, `-c` the negative ones, negated (`co_neg`).
   For the bare type `Counter` of a parameter nothing says that a counter can be destroyed, so these operators and
   `copy` are `unprovenConstraint` there, and allowed for `Counter[_]` (`ok_*`).
8. `c \|= d` raises the count of each `k` of `d` with `n(d, k) > 0` to
   `n(d, k)` if it is less, and removes nothing (`ct_ior_*`).
9. `c += d` is `c.update(d)` and `c -= d` is `c.subtract(d)`, each followed by
   a walk that removes the counts of 0 and below; `c &= d` is one walk that
   lowers a count to `n(d, k)` or removes a key that `d` lacks. **The walk
   ends too early.** It stops once it has seen as many keys as are left, so
   each key it removes leaves one at the end that it never sees. There, `+=`
   and `-=` leave counts of 0 and below, and `&=` leaves counts that are too
   high and keys that `d` lacks (`ct_iadd_*`, `ct_isub_*`, `ct_iand_*`).
   Others have reported
   it: `modular/modular#7658`, open, and `#7641`, closed.
10. `c == d` if `n(c, k) == n(d, k)` for every key of either (`co_eq`).
    `c.le(d)` and `c.lt(d)` ask `n(c, k) <= n(d, k)`, or `<`, for the keys of
    `c` alone; `c.ge(d)` is `d.le(c)` and `c.gt(d)` is `d.lt(c)` (`cq_ops`).
    So `c.lt(d)` holds for an empty `c`, and a negative count in `d` alone
    is not seen, which others have reported too: `modular/modular#7642` and
    `#7696`, open. The signs `<` and so on do not exist (`co_cmp_op`).
11. A key that owns something is copied when it is counted, and then goes the
    way of a dictionary's key (`co_key_owner*`, `ow_co_*`).

Points 2 to 10 were tested on 600 random programs with `Int` keys; what the
points predict was printed in 599. In the other, the walk of point 9 met a
dictionary that was built again while it ran. 25 are `random_*`.

## Probes

`co_*`: one operation each; `ct_*`: every operator on all pairs of missing,
-2, 0, 1 and 3, in two orders of the keys; `cq_*`: the comparisons on the same
pairs; `ow_co_*`: what happens to keys that print their moves.
