# Feature: sets

A feature of the rule loop (#1770)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
beside [dict](../dict/README.md) and
[in-operator](../in-operator/README.md). A set is the keys of a
dictionary: what the rule of `dict/` says of braces with an expected type
(its point 1), keys (3), loops (7), the table (8), the hash (9) and errors
(10) holds here for the elements. This folder has what differs.

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop).

1. **Name and literal.** The literal `{a, b}` needs no import, but the
   name `Set` does, `from std.collections import Set`
   (`sy_import_*`). `Set[T](a, b)` takes the elements, `Set(xs)` the
   elements of a list, `Set("abc")` one string (`l_set_ctor_*`,
   `kt_set_from_str`), and `Set[T]()` or `{}` with an expected type is
   empty (`l_set_empty_brace`). `Set(range(4))` is `noMatchingInit`
   (`ow_setctor_range`).
   - The elements of a literal take one type together, as those of a list
     literal do, and what cannot is `typeMismatch` (`mg_set_*`). With an
     expected type each converts to it, on the right side of a set
     operator too (`mg_setop_ctx`).
   - An element that is no key is `noMatchingInit` in a literal
     (`l_set_nohash`) and `typeMismatch` where the type is written
     (`kt_nohash_set`).
2. **Building it.** The elements are evaluated left to right into hidden
   temporaries, copied once each into the set, in order, and the
   temporaries die last to first (`l_set_lit_T`, `ow_setctor`,
   `ow_set_vars`). `Set(xs)` copies the elements of the list too, even
   from `xs^` (`ow_setctor_list`, `ow_setctor_list_mv`). So the type must
   be copyable (`kms_lit`, `kms_ctor`). An element
   equal to an earlier one replaces it, and the earlier one dies
   (`k_set_dup`).
3. **Changing it.** `add(x)` replaces an equal element: the old one dies
   and the position is kept (`k_add_dup`). `insert(x)` does the same and
   gives the old one in an `Optional` (`k_setins_dup`).
   - `remove(x)` and `discard(x)` destroy the stored element, then `x`
     (`k_set_remove`). Without such an element, `remove` raises an `Error`
     that prints `DictKeyError[…]()` (`ra_setremove_err`), and `discard`
     does nothing (`so_len_after`).
   - `pop()` moves the last element out (`k_set_pop`, `so_pop`), and
     raises the `Error` `Pop on empty set` (`ra_setpop_err`).
   - In `except e` both give `Error`, never a type of their own
     (`wt_er_setpop`, `wt_er_setremove`).
4. **Set operators.** Each looks elements up with `in`, so it hashes them
   again (`h_setops`). `a` and `b` stay as they are, and the results keep
   an order (`so_orders`, `m_*`):
   - `a & b` holds copies of the elements of `a` that are in `b`, in the
     order of `a`; `a - b` of those that are not in `b`; `a ^ b` those of
     `a - b`, then those of `b - a`.
   - `a | b` is `a.copy()`, then each element of `b` is copied and stored,
     so where both have an element the one of `b` stays, at the place of
     the one of `a` (`k_set_union`).
   - `a |= b` stores copies of the elements of `b`, and `a -= b` removes
     from `a` each element of `b` (`k_set_ior`, `k_set_isub`).
     `a ^= b` builds the set `a ^ b`, then the old `a` dies
     (`k_set_ixor`).
   - `a &= b` depends on the sizes. When `b` has fewer elements than `a`,
     a new set takes copies of the elements **of `b`** that are in `a`, in
     the order of `b`, and the old `a` dies. Otherwise the elements of
     `a - b` are copied, removed from `a`, and the copies die
     (`k_set_iand`, and `m_*_and_*`).
   - `union`, `intersection`, `difference` and `symmetric_difference` are
     the operators, and `update`, `intersection_update`,
     `difference_update` and `symmetric_difference_update` the
     assignments (`so_upd`). A list is no operand (`so_wrong_updatelist`,
     `so_plus`).
   - `<=`, `<`, `>=` and `>` test for a subset, a proper one with `<` and
     `>`, and `==` for the same elements in any order (`so_cmp`).
   - `s |= s` and `s -= s` are `argumentExclusivity`
     (`x_set_union_self`, `x_set_isub_self`), and `s | s` is accepted
     (`x_set_ops_self`).
5. **The rest.** `len`, a truth value, `clear`, `copy`, `print` as
   `{1, 2}` and loops are as for a dictionary, and a loop finds its set
   once too (`loop_index_*`, `loop_made_*`). The element of a loop
   cannot change. A set has no subscript, no `reversed` and no `+`
   (`so_index`, `so_reversed`, `so_plus`), and is not copied implicitly
   (`so_copy_impl`). A set of elements that cannot be copied allows `add`,
   `remove`, `pop`, `in`, `len` and `for x in s^` (`kms_*`).
   Every method and operator that takes another set is
   `violatedConstraint`, and `hash` is `typeMismatch` (`kms2_*`).

The predictions of [dict](../dict/README.md#tested-by-prediction) were made
over sets too.

## Probes

`K` prints when it is made, copied (a copy adds 100 to its number) and
destroyed, and two are equal when their last digits are. `KM` cannot be
copied.

- `l_*`, `mg_*`, `sy_*`, `wt_*`: literals and types; `kms_*`: elements that
  cannot be copied (`kms2_*` with a second set); `ml_*`: mixed literals;
  `ni_*`: files that do not import `Set`; `k_*`, `ow_*`: copies and deaths.
- `m_ab_OP_XY`: the operator `OP` and its assignment on a set of `a` and `b` and one of
  the letters after it, `n` for none; `m_n_OP_XY` on an empty set.
- `so_*`: results of the operations; `ra_*`, `er_*`: raising; `x_*`,
  `ro_*`: a set that cannot change; `loop_*`, `t_*`: loops and the table.

Loops that change the set or its elements are left out as likely compiler
bugs, as [for a dictionary](../dict/README.md#probes).

## Status

The model has sets: `behind.json` lists every probe here on which it is
behind.
