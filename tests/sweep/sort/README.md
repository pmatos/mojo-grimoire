# Feature: sort

Part of the feature "everyday functions" (#1824) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
whose main page is [functions](../functions/README.md). This folder covers
`sort`. Its order of comparisons and moves is visible: in the lines that a
comparison prints, and in the order of equal elements.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **The call.** `sort(xs)` is in the prelude, sorts in place and gives
   nothing (`so_int`, `so_stmt_value`). `sort(xs, f)` sorts by a function
   that says whether its first argument goes before its second, a nested
   function or a lambda with captures included (`so_kwcmp`, `so_closure`,
   `so_lambda`, `so_lam_cap`). The parameters are `span` and `cmp_fn`
   (`so_kw2`). A function with captures sorts by the same steps (`sc_steps`,
   `sc_kinds`, `sc_def_twice`), and has to fit in the same way (`sc_misfit`,
   `sc_one`, `sc_result`, `sc_raises`). `sort[stable=True](xs)` keeps equal elements in order
   (`so_stable`, `so_stable_cmp`). The brackets take `stable`, a `Bool`, and
   `T`, the type of the elements, by keyword only (`ns_s4` to `ns_s11`).
   - `xs` is a list, an array, a `Span` or a slice that can change: a
     variable, a field, an element or a `mut` parameter (`so_array`,
     `so_span`, `so_slice`, `so_field`, `so_elem`, `so_mutparam`).
   - The elements are `Copyable`, and `Comparable` unless there is an `f`
     (`so_cmp_noncmp`, `so_tuple`, `so_str`, `so_bool`).
   - **Everything that does not fit is `noMatchingInit`**: a place that
     cannot change, a temporary, a literal, a tuple, a `String`
     (`so_readonly`, `so_tmp`, `so_lit`, `so_tuple_2`, `so_string`), a list
     of lists or of `Optional` without an `f` (`so_lists`, `so_optional`;
     with one, `so_llcmp`), a list of a type that only moves
     (`so_moveonly`), an `f` with other types, another
     number of parameters, another result, `var` parameters or `raises`
     (`so_cmpwrong`, `so_cmpone`, `so_cmpint_ret`, `so_cmp_varparam`,
     `so_cmpraises`), and `sort[f](xs)` (`so_paramcmp`).
   - `xs.sort()` is `unknownAttribute` (`so_method`), and an overloaded
     `f` is `ambiguousCall` (`so_overfn`). `sorted` does not exist
     (`sorted`).
   - `sort` changes the elements and not the list, so a reference to an
     element stays valid, and then shows whatever is in that place
     (`so_ref_after`, `so_ref_after2`, `so_ref_use`), until the list itself
     changes (`so_ref_append`).
2. **`less(a, b)`** below is `f(a, b)`, or `a < b` without an `f`. The
   elements are only moved, never copied (`so_mv4`, `so_C4`).
3. **Fewer than 32 elements: insertion.** For each `i` from 1 up, the
   element at `i` is moved out. While there is an element before the hole
   and `less(moved, before)`, that one moves up into the hole. Then the
   moved element goes into the hole. So an element that stays is moved
   twice (`so_mv2`, `so_mv7`), and equal elements keep their order
   (`so_unstable4`, `so_ties20`). `stable` changes nothing here
   (`so_mv7s`, `so_C6s`).
4. **32 or more, without `stable`: quicksort** of the part from `lo` up to
   `hi`, not included. A part of fewer than 32 is sorted by point 3.
   `swap(i, j)` moves `i` out, `j` into `i`, and `i` into `j`, and does
   nothing when `i` is `j`.
   1. The pivot goes to `lo`. With `mid = lo + (hi - lo) // 2` and
      `last = hi - 1`: if not `less(a[mid], a[lo])`, `swap(mid, lo)`; then
      if not `less(a[lo], a[last])`, `swap(lo, last)`; then if not
      `less(a[mid], a[lo])`, `swap(mid, lo)`.
   2. If `lo > 0` and not `less(a[lo - 1], a[lo])`, the pivot is equal to
      the element before the part, so the elements equal to it are moved to
      the left and left out. With `i = lo + 1` and `j = last`, repeat:
      raise `i` while `i < j` and not `less(a[lo], a[i])`; lower `j` while
      `less(a[lo], a[j])`; stop if `i >= j`; `swap(i, j)`, raise `i`, lower
      `j`. Then `swap(i - 1, lo)`, and go on with the part from `i`.
   3. Otherwise, with `i = lo + 1` and `j = last`, repeat: raise `i` while
      `less(a[i], a[lo])`; lower `j` while `i < j` and not
      `less(a[j], a[lo])`; stop if `i >= j`; `swap(i, j)`, raise `i`, lower
      `j`. Then `swap(i - 1, lo)`, sort the part from `lo` up to `i - 1`,
      then the part from `i`.

   There is no limit on the depth, so some lists take a time that grows
   with the square of the length (reported as `modular/modular#8030`).
   Equal elements lose their order (`so_ties40`, `so_lcg64`, `so_lcg100`,
   `so_lcg50cmp`).
5. **32 or more, with `stable`: merging.** Runs of 32 are sorted by point
   3, the last one may be shorter. Then neighbours are merged, for widths
   of 32, 64 and so on. A merge moves the smaller of the two first elements
   to a buffer, the left one unless `less(right, left)`, then what is left
   of either run, then moves everything back. A run without a neighbour
   stays (`so_ties40s`, `so_lcg100s`).
6. **A NaN**, or an `f` that is no order, gives what these steps give
   (`so_nan`, `so_const_cmp`, `so_const_cmpf`, `so_le_cmp`).

7. **The list may be any place that can change**: a variable, a field, an element, a `ref`,
   and what a getter, a method or a pointer gives (`rf_*`). A value of a `Dict` cannot
   change, so `sort(d["a"])` is `noMatchingInit` (`rf_dict_value`).

## What the model lacks

`sort(b[])`, `sort(b.get())` and `sort(p[])` are `noMatchingInit` in the model (`rf_getter`,
`rf_method`, `rf_pointer`, #2501).

## Predictions

A simulation of these steps was compared with the compiler, comparison by
comparison and move by move, on lists of up to a few hundred elements:
168 of 168 random lists without `stable`, 96 of 96 with it, 5 of 5 lists
built to be slow (up to 571,917 steps), and 60 of 60 with an `f`, with NaNs
or of `Int`. The probes `so_lcg*` make their lists with a small generator
of their own.

## Not recorded

- `partition` puts the smallest `k` elements first. The order inside the
  two halves is not worked out; no program of the public collection calls
  it.
