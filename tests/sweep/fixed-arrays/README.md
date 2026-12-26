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
   (`ac_positional*`, `ac_literal_paren*`, `ac_list`); `n = 0` is an empty
   array (`ac_zero`). A `lambda` after `fill_with=` takes an `Int` and gives a
   `T`, so `lambda i: 1` makes `Float64`s (`mo_k_*`); `f` has no parameter in
   brackets there, and `f[i]` gives a `T` (`mo_k_k7`, `mo_k_k8`).
   `Array[T, n]` with `n` below 0 is a type; only making one is a failed
   instantiation (`ac_neg`, `mo_m_m21` to `mo_m_m29`), and `= []` fits nothing.
2. `a.length` and `a.T` are the parameters (`am_length_param`,
   `am_T_param`), and generic code finds both (`am_param_*`, `ac_infer_len`).
3. `a^.concat(b^)` moves every element once (`am_concat_*`).
   `a^.repeat[k]()` ends `a`: it copies the elements `k - 1` times, in order,
   then moves the originals to the end; `a.repeat` without `^` is an implicit
   copy (`am_repeat*`, `ow_ar_repeat_*`). `T` must be `Copyable`. The
   parameter is named `n` and must be shown to be above 0: a constant that is
   not is a violated constraint, and in generic code one that no `where`,
   `comptime if` or `comptime assert` shows is unproven, as is a `Float64`.
   Another type does not convert, a value of run time is no constant, and
   the call takes no arguments (`mo_a_*`, `mo_d_*`).
   `a^.deinit_with(f)` gives each element to `f`, by position only, and a
   `lambda` there needs no type (`am_deinit_with`, `mo_h_*`, `mo_o_*`).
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
   `st_tuple`). `StaticTuple[T, n].__init__(a, b, …)` is the same call, and
   the elements may stand in its brackets, where their number is checked
   (`st_params`, `mo_k_k15` to `mo_k_k18`).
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
    length is a failed instantiation (`ow_il_wrong_tuple`). `Index` takes
    `Int(x)` of any `Intable` `x`, also of `1.5`, and nothing else
    (`il_bad`, `mo_f_i*`, `mo_n_n6` to `mo_n_n10`).
12a. `IndexList[n, element_type=DType.k]` and `Index[dtype=DType.k](…)` store
    each number as one of the type `k`, so 300 is 44 as a `uint8`, and give it
    back as an `Int`. It is a type of its own, but for `int64`, which is the
    default; a type with a point is a failed instantiation. `cast[DType.j]()`
    converts all numbers. A `uint32` prints as an `Int32`: 4294967295 as `-1`
    (`il_eltype`, `mo_m_m1` to `mo_m_m15`, `mo_n_*`, `mo_r_r1`).
12b. The brackets of `StaticTuple[T, size]`, `IndexList[size]` and `BitSet[size]`
    are read from the left. One argument too many comes first (`arityMismatch`),
    also a type of the numbers without its name, `IndexList[2, DType.int32]`; then
    one that is no type or no number where the other is asked (`typeMismatch`);
    then one that is missing (`arityMismatch`). A size below zero makes a type
    (`type-arguments/sz_*`, `type-arguments/lt_*`).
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

## Probes

`ac_*`: making arrays; `am_*`: their members; `ow_ar_*`: arrays of values that
print their moves; `st_*`: `StaticTuple`; `il_*`, `ow_il_*`: `IndexList`;
`mo_*`: the details of points 1, 3, 9, 12 and 12a.
