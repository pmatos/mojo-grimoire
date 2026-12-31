# Feature: the constructors, operators and methods of `List`

A feature of the rule loop (#1891)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): which
elements each constructor, operator and method of a list copies, moves and
destroys, in which order, what capacity it leaves, and how a wrong call is
rejected. It combines with the order of operands
([operand-order](../operand-order/README.md)), copies and moves
([transfers](../transfers/README.md)), deaths
([destruction](../destruction/README.md)) and keyword arguments
([keywords](../keywords/README.md)). Slices are in
[views](../views/README.md), pointers into a list in
[allocations](../allocations/README.md).

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis was that a list only moves elements where its text says so,
and that such a move cannot be seen. The probes with a move initializer that
prints (`mv_*`, `mb_*`, `me_*`) broke it: a list keeps its elements side by
side, so making room, closing a gap and swapping all move elements.

Below, `n` is the length, and *growing to* `k` means: if the capacity is less
than `k`, it becomes the larger of `k` and twice the capacity, and every
element moves once, the first one first (`mv_grow_many`, `oa_iadd_grow`).
Moving a list as a whole moves no element (`mv_move_list`, `mb_nested_list`),
and an element with no move initializer of its own moves its fields
(`mb_append`).

1. **Taking elements in.**
   - `append(v)` grows to `n + 1`, then `v` moves in (`mv_append*`).
   - `insert(i, v)` grows to `n + 1`. Then the elements from the last one
     down to the one at `i` each move one place on, and `v` moves in
     (`mv_insert*`, `me_insert_mid`).
   - `extend(ys^)` and `xs += ys^` grow to the sum of the lengths, then the
     elements of `ys` move in, in order. None is copied or destroyed
     (`mv_extend`, `mv_iaddv`). `extend` with an array or a view grows
     first too, then copies each element (`mv_extend_span`,
     `me_extend_arr`).
2. **Taking elements out.** `pop()` and `pop(i)` move the element twice:
   out of the list, and to where the call gives it. Between the two moves
   the elements after it move one place back, in order (`mv_pop*`,
   `me_pop_all`). `clear`, `shrink` and a `resize` to a smaller length
   destroy the elements they remove, the first one first, and move nothing
   (`mv_clear`, `mv_shrink`, `mv_resize_less`). The capacity stays.
3. **Rearranging.** `swap_elements(i, j)` moves the element at `i` away, the
   one at `j` to `i`, and the first to `j`; with `i == j` nothing moves
   (`mv_swap*`, `me_swap_adj`). `reverse()` swaps the first with the last,
   and so on to the middle (`mv_reverse*`). `unsafe_set(i, v)` destroys the
   old element, then `v` moves in (`mv_unsafe_set`).
4. **Capacity.** `reserve(k)` with `k` above the capacity makes it exactly
   `k` and moves every element; otherwise it does nothing (`mv_reserve*`).
5. **`resize(k, v)`** borrows `v`. With `k > n` it grows to `k`, then copies
   `v` once for each new element. `v` keeps its value; one made for the call
   dies after it, even when no copy was needed (`t_resize*`, `mv_resize_*`,
   `rs_order`). It cannot be given an element of the list itself
   (`resize_self_ref`, `argumentExclusivity`).
   `resize(unsafe_uninit_length=k)` does the same with no fill: it needs no
   copyable elements, and leaves the new ones without a value (`rs_un*`,
   `un_resize_kw`). Such an element, or a part of it, gets a value by an
   assignment, through a `ref`, a `mut` argument or a pointer (`un_*`). To
   read, copy or print one before that is not defined, and so is the end of
   one whose type has a destructor, which an assignment runs too: an
   uninitialized `String` is given its value by `unsafe_write` (`un_string`).
6. **Constructors.**
   - `List[T](capacity=k)` is an empty list with room for exactly `k`
     (`ct_cap*`).
   - `List[T](length=k, fill=v)` is an empty list on which `resize(k, v)`
     ran: `k` copies of `v`, which is borrowed, and capacity `k`
     (`ct_fill*`, `ci_*`). Both keywords are required. `T` must be
     copyable. `v` is converted to `T` as an argument is (`ci_f64`, `ci_im`,
     `ci_opt`, `ci_empty`). Braces are the arguments of an initializer of `T`, also in
     `Array[T, n](fill={…})`: `{3}` fills with `Int(3)`, and is a set only for
     `List[Set[Int]]` or with no `T` written (`fb_*`). Braces for `length`, `capacity` or
     `unsafe_uninit_length` are a call of `Int` (`bn_*`).
   - `List[T](unsafe_uninit_length=k)` has `k` elements without a value
     (`ct_un*`). An assignment gives one its value, also through a raw address
     (`un_*`, `ur_*`).
   - `List[T](e)` with a list, an array, a view, a range, a dictionary or a
     set copies every element. Each copy moves three times on its way in, and the next
     element is copied only after that (`ct_pos*`, `mc_*`). `e` is borrowed, so `ys^` and
     a value made for the call die once the list is done (`ct_pos_move`,
     `ct_pos_temp`, `ct_pos_lit`). The capacity is the length
     (`ct_pos_cap`).
   - `List(e)` finds `T` from the elements of `e`, and `iterable=e` is the
     same (`it_keyword`). `e` may also be an `Optional`, which has one
     element or none (`it_opt*`), the keys, values or items of a dictionary
     (`it_dict*`, `it_items`), and what `reversed` or `iter` gives (`it_rev*`,
     `it_iter`). A dictionary gives its keys (`it_dict`). The elements are not
     converted: `List[UInt8](range(3))` is `noMatchingInit`
     (`it_typed_other`), and so are text, a number, `enumerate` and `zip`
     (`it_string`, `it_int`, `it_enumerate`, `it_zip`).
   - What `List(e)` runs is this: `var it = iter(e)`, a `reserve` of
     `it.bounds()[0]`, and `for var x in e: made.append(x^)`. A dictionary or a
     set copies each key once, and the copy moves three times (`lt_dk*`,
     `lt_st*`, `lt_keys`, `lt_vals`). An `Optional` is borrowed, also when it is
     written `o^`, and each iterator over it holds a copy of the value that
     has moved twice. The first iterator dies once it has given its bounds. The
     value of the second one then moves five times into the list (`lt_op*`,
     `lp_1`). Of `iter(o)` the list walks a copy, which moves no more (`lt_it1`,
     `lt_it4`). An `Optional` of what cannot be copied is no iterable (`lp_2`,
     `lp_3`), and neither are two or more values (`lt_two*`).
   - `List[T](copy=ys)` is a copy of `ys` with its capacity, and
     `List[T](move=ys^)` is `ys`. At the last use of `ys`, or with a value
     made for the call, `copy=` takes the list itself and copies nothing, as
     for any type ([made-copies](../made-copies/README.md);
     `ct_copy*`, `cc_copy_*`, `cc_move_*`), unlike `ys.copy()`, which always copies
     (`cc_copy_meth_last`).
   - Without its brackets, `List(…)` takes `T` from `fill` or from the
     elements, with the type that a variable holding them has, whatever type
     the place of the call has (`ci_inf_*`, `ci_annot_inf`, `ci_ret_inf`). `List()` and
     `List(capacity=k)` have nothing to take it from (`ct_cap_notype*`).
   - What fits no constructor is `noMatchingInit`, after the errors of the
     arguments themselves (`ct_len_only`, `ct_unknown`, `ci_fill_undef2`),
     and so is `List[M](ys)` when the elements cannot be copied
     (`ct_pos_M*`).
   - `Array[T, n](fill=v)` builds `n` copies of `v` in place, with no move.
     `v` is borrowed, and `T` must be copyable. The type arguments cannot be
     left out (`af_*`). The type may be written with a compile-time constant or
     a parameter, or stand behind a name (`ac_*`). A keyword that no constructor
     of the array has is `noMatchingInit` (`ak_misnamed`, `ak_both`).
   - A list that nothing uses dies before the values made for the call
     (`ci_call`, `mc_temp`), as any call's result does.
7. **Operators.** They need copyable elements, `violatedConstraint`
   otherwise (`ar_add_M`, `ar_iadd_M`, `ar_mul_M`, `ar_imul_M`).
   - In generic code the bounds of `T` must give what is needed, else it is
     `unprovenConstraint`: `Copyable` for `+` and `+=`, `Copyable` and
     `Deinitable` for `*` and `*=`, and `Equatable` for `try_index`. The same
     holds for a list of lists of `T` (`oa_gen_*`, `oa_generic_mul`).
   - `xs + ys` borrows `xs` and takes `ys`: it copies `xs`, capacity
     included, and extends the copy with `ys` (`ar_add_*`, `oa_add_cap2`). So `ys`
     must be a value made there, `ys^` or `ys.copy()`; a plain variable is
     `implicitCopy`, even at its last use (`ar_add`).
   - `xs += ys` is `xs.extend(ys)` for a list, and takes no array or view
     (`ar_iadd_arr`, `ar_iadd_view`).
   - `xs *= k` with `k <= 0` clears the list. Otherwise it copies the list
     aside, grows it by the rule of `reserve` to `k * n`, copies the elements of that copy
     `k - 1` times, and destroys it, also when `k` is 1 (`ar_imul*`,
     `mv_imulv`).
   - `xs * k` with `k <= 0` is a new empty list. Otherwise it is a copy of
     `xs` on which `*= k` ran (`ar_mul*`, `oa_mul_cap`).
   - The right operand is converted to `List[T]`, or to `Int` for `*`, as an
     argument is, `typeMismatch` otherwise (`oa_lit_conv`, `oa_mul_u8`). There is no
     `k * xs` (`ar_rmul`), and `[1] + [2]` adds two arrays, which have no
     `+` (`ar_paren_print`).
   - `__add__`, `__mul__`, `__iadd__` and `__imul__` can be called by name;
     the parameter of the last two pairs is `other` and `x` (`ar_named`,
     `oa_named_*`).
8. **`try_index(v, start=0, stop=None)`** searches as `index` does, and
   gives an `Optional[Int]`, empty where `index` raises (`ti*`).
9. **`xs^.deinit_with(f)`** takes the list and calls `f` with each element,
   the first one first. The element goes straight to `f`, with no move
   (`dw*`, `md_dw*`). `f` is a function that does not raise, gives nothing
   and takes its parameter `var` or `read`; a `read` one leaves the element
   to be destroyed after each call (`dw_read`). Anything else is
   `typeMismatch` (`dwf_4`, `dwf_6` to `dwf_8`, `dwf_18`). The name of the parameter
   cannot be used (`md_dw_kw`), and a variable that holds a function is
   refused (`md_dw_val`, `dwf_1`, `dwf_22`).
   - `f` may be a closure, under the same conditions. It is borrowed, so what
     it captures lives until the last element is taken, and what it
     captures `mut` shows its changes afterwards (`dwf_9` to `dwf_14`). A
     variable that holds a closure fits when the closure captures
     something (`dwf_15`, `dwf_23`).
10. **A literal** `[a, b, …]` of a list or an array evaluates its
    elements, reads them, and then moves each into the literal, the
    first one first, wherever the literal stands: in a declaration, an
    assignment or a `return`, as an argument, or in another literal
    (`la_*`, `lx_*`, `ld_*`). A variable moved there at its last use
    moves once before, as it is read (`lx_look`, `lx_var`), and one
    written `x^` does not (`lx_var_keep`). Those moves and the copies of
    the other elements happen in the order of the elements (`lo_*`). The
    literals in a stored one are built in their turn (`la_nested`), and
    those in an argument once all elements are evaluated
    (`lx_nested_look`).

11. **`_PointerType` and `_InteriorOrigin`** are named on a list or on its type.
    The first is the type `Pointer[T, MutUntrackedOrigin]` (`lp_name`, `lp_const`,
    `lp_eq*`, `lp_arg`, `lp_decl`, `lp_opt`, `lp_param`). `xs.unsafe_ptr()` has the
    origin of the list, so it does not convert to it (`lp_from_ptr`, `lp_of_value`).
    The second gives the origin of the elements from that of a list. As a value
    each may only be discarded (`lp_disc`, `lp_bare`, `lp_origin_*`): it is no
    `Int`, is not printed and is not assigned (`lp_int`, `lp_print`,
    `lp_assign`). An array and an `Optional` have neither (`lp_array`, `lp_optional`).

A negative length or capacity for a constructor is undefined, so no probe
records one.

## The probes

- `plain*`: elements of type `Int` and others without an output of their
  own. `owners*`: a struct that prints when it is copied and destroyed.
  `moves*`: one that also prints when it is moved. `others*`: elements
  that can be moved but not copied. `literals*`: one that a variable's last
  use can move. `whole`: programs of their own.
- `ct_`, `ci_`, `cc_`, `mc_`: constructors. `fi_`: the value of `fill`.
- `ar_`, `oa_`: operators, by name too.
- `mv_`, `mb_`, `me_`, `md_`: moves in each method. `t_`, `pop_`,
  `resize_`, `rs_`: `insert`, `pop` and `resize`.
- `af_`, `ac_`, `ak_`: the array with `fill`, with constants, and its other
  keywords. `it_`, `lt_`, `lp_`: `List` of any iterable. `la_`, `lx_`, `ld_`, `lo_`: literals.
- `un_`: elements without a value. `ti`, `dw`: `try_index` and `deinit_with`;
  `dwf_`: `deinit_with` with other functions and closures. `lx_for_`: loops
  over a literal. `pointer_type_1`: the private types of a list.
- `ax_`, `lj_`, `vw_`: lists in fields, tuples and loops, forms taken from
  a large program, and the methods of a view that change a list.

`List(e)` of a wrong call has the error of that call (`it_map`, `lk_m*`,
`lk_n*`). In generic code `List(d)`, `List(d.keys())` and `List(s)` of a
`Dict[T, V]` and a `Set[T]` are `unprovenConstraint` without the bound `KeyElement`,
and lists of `d.values()`, `d.items()`, `enumerate(d.keys())` and
`List[T]` are fine (`it_generic`, `lk_g*`, `lk_h*`).

**Braces in a list.** In a literal that is the whole value of a variable or an
assignment, an element `{…}` is made in its turn, and one that fits no initializer is
`noMatchingInit`, also in a tuple and an `Optional` (`bl_s*`, `bl_t1`, `bl_t5`). In an argument the
values in all braces are computed first, and a misfit is the `typeMismatch` of the whole
argument (`bl_t2`, `bl_t3`, `bl_t6`). `bl_r*` search a list for a struct passed in registers.

## Status

The programs on which the model is behind are in `behind.json`. By cause:

- `Array[T, n](uninitialized=True)` is not in the model (`af_uninit`, #2501).
- A `for` over an array literal, or over `a^`, moves the array whole into the
  iterator, and all its elements once more when the iterator dies, those that
  the loop has taken too: a likely compiler bug,
  `docs/conformance/compiler-bugs/issue-2060-array-owned-loop.json` (`lx_for_*`, #177).
- A list of keys of the type `T: KeyElement` that nothing destroys (`lk_i1`, #2501).
- Braces with braces in them, where the inner ones fit no initializer, are `typeMismatch`
  (`bl_s6`), and the values in braces in an argument are not computed before the
  initializers of the braces to their left (`bl_t2`), both #2501.

A keyword given twice is a syntax error (`ci_dup` in `tests/parse`).
