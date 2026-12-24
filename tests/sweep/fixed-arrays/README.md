# Feature: arrays of a fixed size (rest of Array, StaticTuple, IndexList)

The probes and the rule of #2060
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
`Array[T, n](fill=v)` and array literals are in
[list-members](../list-members/README.md), the members that the model has in
[semantics-array-methods.md](../../../docs/decisions/semantics-array-methods.md).

In one sentence: `Array` holds `n` places that can be borrowed;
`StaticTuple` is a value like a number, whose elements are read and written as
copies; `IndexList` is a `StaticTuple` of `Int` with arithmetic.

## Rule

### Array

1. An array is made from a literal, from `fill=`, or from one of:
   - `Array[T, n]()`: every element is `T()` (`ac_default*`,
     `ow_ar_default_*`); `T` must have one (`ac_default_nodef`);
   - `Array[T, n](fill_with=f)`: element `i` is `f(i)`; with
     `fill_with_unrolled=f` it is `f[i]()` (`ac_fillwith*`, `ac_unrolled`,
     `ow_ar_fw_order`).
   The elements are built in their places, in order, with no move. Elements
   as arguments, a list, or a literal in parentheses fit nothing
   (`ac_positional*`, `ac_literal_paren*`, `ac_list`), and `n` below 0 is a
   failed instantiation (`ac_neg`); `n = 0` is an empty array (`ac_zero`).
2. `a.length` and `a.T` are the parameters (`am_length_param`,
   `am_T_param`), and generic code finds both (`am_param_*`, `ac_infer_len`).
3. `a^.concat(b^)` moves every element once (`am_concat_*`).
   `a^.repeat[k]()` ends `a`: it copies the elements `k - 1` times, in order,
   then moves the originals to the end; `k = 0` is a violated constraint, and
   `a.repeat` without `^` an implicit copy (`am_repeat*`, `ow_ar_repeat_*`).
   `a^.deinit_with(f)` gives each element to `f` (`am_deinit_with`).
4. A constant index out of range is an error at compile time, another one
   stops the program (`am_idx_*`). A slice of an array is a view
   (`am_slice*`), and so are its uses in `sort` and `min` (`am_sort*`,
   `am_min`).
5. `==` compares while the elements are equal; `<` finds the first place where
   one of `x < y` and `y < x` holds (`am_eq*`, `am_lt`). `hash(a)` is that of
   a tuple of the same elements (`am_hash*`).
6. An array is never copied implicitly, and so is no key given by name, no
   constant used at run time, and is not unpacked (`am_implicit_copy`,
   `am_dict_key`, `am_comptime*`, `am_unpack`). `swap(a[0], a[1])` is two
   uses of `a` (`am_swap`).
7. `for var x in a^` moves the array into the loop, then each element out.
   **The compiler is wrong after that**: at the end it moves the elements it
   has already given away once more, which is a use of freed memory when they
   own any (`am_iter_owned`, `ow_ar_iter_*`). The same loop over a list moves
   each element once (`ow_ls_iter_owned`). Reported as
   `issue-2060-array-owned-loop`.

### StaticTuple

8. `T` must be `RegisterPassable`, `ImplicitlyCopyable` and `Deinitable`:
   numbers, `Bool`, `StaticString`, small structs that say so; not `String`
   (`st_string`, `st_T`, `st_reg_struct`, `st_static`, `st_simd`).
9. `StaticTuple[T, n](a, b, …)` takes the elements, or one value for all, also
   as `fill=` (`st_args`, `st_one`, `st_fill`). The type is always written
   out, and a literal or a tuple does not convert (`st_infer`, `st_literal`,
   `st_tuple`).
10. `t[i]` gives a copy, and `t[i] = x` sets one, so `t[1].y = 7`,
    `t[i] += 1` and passing `t[i]` as `mut` read, change and write back;
    `ref r = t[i]` has nothing to refer to (`st_set`, `st_aug`, `st_mut_arg`,
    `st_nested*`, `st_ref`, `st_order*`, `st_late`). `t.get[i]()` checks `i`
    at compile time (`st_get*`).
11. It is copied implicitly, compared with `==` and, like an array, with `<`,
    printed as a tuple, and has no loop, `in` or hash (`st_copy_implicit`,
    `st_eq`, `st_lt`, `st_print*`, `st_iter`, `st_in`, `st_hash`). `repr`
    writes `StaticTuple[SIMD[DType.int, 1], 3](Int(1), Int(2), Int(3))`.

### IndexList

12. `Index(a, b, …)` is `IndexList[n](a, b, …)`, which also takes a tuple, a
    literal, one value for all, or nothing for zeros (`il_index`, `il_args`,
    `il_tuple`, `il_literal`, `il_fill`, `il_empty`). A tuple of the wrong
    length is a failed instantiation (`ow_il_wrong_tuple`).
13. `+ - * //` work place by place, between lists only (`il_ops`,
    `il_mixed_add`). `==` is as for tuples, but `<`, `<=`, `>` and `>=` hold
    if they hold at **every** place: `Index(1, 5) < Index(3, 5)` is false, and
    so is its opposite (`il_cmp`).
14. It prints as a tuple, `(4,)` with one element; `repr` writes
    `IndexList[3, int64]((1, 2, 3))` (`il_one`, `il_args`). It has
    `flattened_length`, `reverse`, `get_row_major_strides` and `as_tuple`
    (`il_flat`, `il_as_tuple`), a hash, and no loop (`il_hash`, `il_iter`).

## Left out

What these programs do is not defined, so they are not recorded:
- `StaticTuple[T, n]()`, whose elements hold whatever was there, and
  `StaticTuple[T, n](a, b)` with too few or too many elements: neither
  compiler nor program checks the number. The same for `Index`.
- `t[i]` out of range, also with a constant index, on a `StaticTuple` or an
  `IndexList`. It prints a different number in every run.
- `StaticTuple[Int, -1]()` ends the compiler at `-O3`, with a proper error at
  `-O0`. Reported as `issue-2060-negative-size`.

## Errors with no class

`Index("a")`: "an element of 'args' with type 'String' does not conform to
trait 'Intable'" (`il_bad`).

## Probes

`ac_*`: making arrays; `am_*`: their members; `ow_ar_*`: arrays of values that
print their moves; `st_*`: `StaticTuple`; `il_*`, `ow_il_*`: `IndexList`.
