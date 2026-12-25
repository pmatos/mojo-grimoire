# Feature: slices that give a view

A feature of the rule loop (#1225)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
slice `xs[a:b]`, which copies nothing and gives a *view* of the elements, a
`Span`. It covers what a view is, how long it is valid, what it may alias,
and what converts to one. It combines with settled rules: the steps of an
operation ([operand-order](../operand-order/README.md), #1582), copies and
moves ([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592), raising
([raising](../raising/README.md), #1593) and members of values
([members-places](../members-places/README.md), #1599).

## Rule

This rule explains the recorded result of every probe in this folder and in
[view-types](../view-types/README.md). The hypothesis was that a view is a
`ref` binding to several elements at once. The probes kept it: a view
follows the settled rules of a reference in when it is valid, what it keeps
alive and what it may alias. It differs in one way. A view is also a value,
which can be copied, stored and given a new value.

The probes named `cv_*`, `op_*`, `mb_*`, `sl_*` and `mt_ty_*` are in `view-types/`.

1. **Which slices give a view.** `p[a:b]` calls the getter of `p`.
   - The third part decides by its type, not by its text. With none, or
     one of type `None`, the slice is *contiguous*; with an `Int` it is
     *strided* (`sl_dict_none`, `op_step_none`).
   - A contiguous slice of a `List`, an `Array` or a view gives a view, of
     a value too: `ml(1)[1:]`, `[1, 2, 3][1:]`, `xs[::2][0:1]` (`basic`,
     `lit_slice`, `temp_print`, `er_strided_elem`). A strided slice gives
     a new list, for a `List` only. On an `Array` or a view it is
     `noMatchingMethod` (`op_strided*`).
   - A bound is an `Int`, `None` or an `Optional[Int]`, whose empty value
     counts as omitted (`sl_opt_*`). Any other type is `noMatchingMethod`,
     other integer types included (`sl_i8_bound`, `sl_float_bound`). A
     list literal, and an `Optional` step, are `noMatchingInit`
     (`er_list_bound`, `sl_opt_step`).
2. **Bounds are checked when the slice runs**, and never adjusted. With
   `n` the length, the program fails unless `0 <= a <= n`, `0 <= b <= n`
   and `a <= b`, even when nothing uses the view (`bd_*`, `unused_oob`,
   `discard_oob`). A negative bound does not count from the end, and a
   constant one is no compile-time error (`er_neg_slice_const`). An index
   into a view is checked against the view's own length (`oob_idx`,
   `span_of_span_bounds`). A constant negative index is `negativeIndex`,
   as for a list (`neg_idx`).
3. **Where a view points.** Its type is `Span[E, o]`, with `E` the type of
   the elements and `o` its *origin*:
   - all the elements of `xs`, for a list `xs`; `xs` itself, for an array;
     the origin of `a`, for a view `a`; the origins of both arms, for a
     conditional expression (`ty*`, `mx_ternary_views_ty`). The bounds and
     the indices on the way are not part of it, so `xs[0][0:]` and
     `xs[1][0:]` have one type (`cv_assign_nested`).
   - A view can change its elements when the list can be changed where the
     slice is taken. So it cannot in a view of a `read` parameter, of a
     `ref` parameter with no `mut`, or of the result of a call in the same
     expression, even once the view is kept in a variable (`mt_read_*`,
     `mt_ref_param`, `temp_list_store`, `mx_*_temp`). After `ref r = ml(1)`,
     `r[1:]` can (`mx_ref_temp_store`). A view that cannot change its
     elements is `immutablePlace` where one of them is changed.
4. **Elements.** `a[i]` is a place, like an element of the list: it is read,
   assigned, changed with `+=`, passed `mut`, bound with `ref`, and copied
   from, directly on a slice too: `xs[1:][0] = 8` (`el_*`, `fld`,
   `pass_*`). The change is seen through the list and every other view.
   It cannot be moved out: `transferFromElement` (`el_move`). A store
   destroys the old element just before the new value is written, by the
   rule of destruction for an element (`el_store*`, `qd_storecopy*`).
   `for x in a` borrows each element, `for ref x` can change it, `for var x`
   copies it (`for`, `lf_for*`), and the loop runs over the view as it was
   at the start (`mx_for_rebind`).
5. **A view is a small value.** It copies implicitly, copies no element,
   and has no destructor; `a^` leaves `a` usable (`cp_*`). The slice itself
   cannot be assigned: `immutablePlace` (`store`, `store_span`), nor bound
   with `ref`: `escapingReference` (`ref_bind`), as for any
   register-passable value.
   - `a = e` makes `a` view something else, and writes no element. The type
     of `e` must fit that of `a`, else `typeMismatch` (`rebind*`,
     `cv_assign_field`, `er_rebind_origin_branch`): it may name fewer places
     than `a`, where `a` may show one of several lists (`wq_1`, `w_2`, `wr_3`),
     never others (`wq_2`, `wq_5`). A function's result counts by the origin
     that the function declares (`wr_1`, `wr_5`, `ws_7`).
   - A list, or a view that can change its elements where `a` cannot, is
     converted first. It must name exactly the places of `a`
     (`qi_mut_to_imm_assign`, `wu_5`, `wy_4`), else `unprovenConstraint`
     (`wq_9`, `wu_3`, `wy_5`), as for any view given to an `a` that only
     reads (`wx_7`). A view that only reads, or a list that nobody may
     change, fits no `a` that can change its elements: `typeMismatch`
     (`qi_imm_to_mut_assign`, `wx_1`, `wy_10`).
   - A view made from a view does not depend on the variable it came from
     (`cv_span_of_span`), nor does one that a conditional expression of two
     variables gives (`tn_vars*`).
   - `xs[a:b] if c else ys[d:e]` is a view with both origins, and only the
     bounds of the chosen arm run, after `c` (`mx_ternary_views_*`,
     `tn_bounds*`). A list is an arm beside a view of the same list, as the
     view of all of it (`mx_ternary_list_view`, `tn_same_list_last`), but
     beside a view of another list it is `typeMismatch` (`tn_other_list*`).
   - An arm may be such an expression itself, on either side and as deep as
     one likes: the view has the origins of all the arms, and only the
     conditions and bounds on the way to the chosen arm run (`tn_nested`,
     `ct_3`, `ct_10`, `ct_13`, `ct_20`, `co_3`, `co_4`). A list is an arm there as
     long as the view that it stands beside is one of the same list (`ct_5`, `ct_7`),
     else `typeMismatch` (`ct_6`, `ct_8`). When one arm only reads its elements,
     the whole view does (`ct_15`, `co_7`).
6. **Lifetime.** A use of a view is a use of everything in its origin. The
   list, or the temporary that holds it, lives until the last use of the
   last view, or of a copy of it, a reference to one of its elements, or a
   container that holds the view (`keep*`, `lf_*`, `temp_list*`,
   `hu_list_of_span_ok`). With two origins it keeps both alive, whichever
   was chosen (`mx_ternary_views_life`). The assignment of a new view to
   `a` ends no use early and adds none (`lf_rebind`, `lf_while`). When the
   last use reads a number, such as `len(a)`, or copies an element, the list
   dies before the call that takes it (`lf_len`, `pass_va`); when it lends
   an element, after (`pass_rd`).
   - A place in parentheses with `^`, such as `(xs^)[1:]` or `(x^).n`, is only
     read, and by reference: nothing moves, a view of it cannot change its
     elements, and `xs` lives on by its own uses (`mx_xfer_recv`, `tr_*`,
     `tf_*`; [transfers](../transfers/README.md)). Without the parentheses,
     `xs^[0:]` is a syntax error (below).
   - A view on a line of its own is made, with its bounds checked, and
     dropped: a temporary under it dies there (`lf_temp_stmt`, `dr_*`).
7. **Invalidation.** A change of the list *itself* makes every view of its
   elements invalid; a later use is `invalidatedReference`.
   - Such a change is an assignment to the list, or to a value that holds
     it, a method that takes `mut self`, such as `append`, `pop` or
     `reverse`, and passing it, or a value that holds it, `mut`, whatever
     the call does (`iv_*`, `hu_method_grow`, `hu_swap`).
   - A change of an *element* is not one: `xs[1] = 5`, `xs[0].append(5)`
     with `a = xs[0:1]`, or a store through another view (`set_ok`,
     `iv_outer_inner*`, `iv_through_span*`). Nor is a change of a sibling
     field.
   - Indices are not told apart, as origins have none: a change of `xs[1]`
     makes a view of the elements of `xs[0]` invalid (`iv_inner`). The parts
     of a tuple are (`hu_tuple_*`).
   - An array's elements are the array, so nothing but a move of the array
     makes a view of it invalid: after `xs = [4, 5, 6]` the view shows the
     new elements (`iv_array*`, `vm_a_*`).
   - The table `vm_VIEW_CHANGE` gives six views of the fields of a struct
     against seventeen changes.
   - `a` is valid again once it is assigned a new view, on every path to
     the use (`iv_refresh`, `mx_branch_*`, `hu_loop_*`). Its copies and a
     `ref` to it stay invalid (`mx_refresh_*`, `mx_ref_refresh`).
   - The check follows the paths of the function: a change on one path, or
     in a loop that comes round to the use, is enough (`iv_branch`,
     `iv_loop`, `iv_for_append`, `hu_try`).
   - A change made by a later operand counts too: `f(xs[0:], xs.pop())`
     (`hu_mut_in_*`), while an index or argument that is a number is
     already read (`hu_append_index`, `iv_store_same_stmt`).
   - Moving the list away is `uninitializedUse` at the next use of the view
     (`iv_move*`, `hu_move_struct`).
8. **Aliasing in one call.** A view passed to a call counts as an access of
   its origin: a changing one when the parameter's view can change its
   elements, also if the callee never does, and a reading one otherwise.
   Two accesses that may overlap, one of them changing, are
   `argumentExclusivity` (`ex_*`, `hu_xfer_call_*`, `al_*`). So
   `print(xs[0:1], xs[1:2])` is rejected, although the parts are disjoint,
   and so are `print(a, a)`, `print(a, xs)` and `(a, b)`.
   - Views of a `read` parameter are free of it (`ex_two_read`,
     `mt_imm_two`), as are parameters of type `Span[mut=False, Int, _]`,
     which take any view as a reading one (`qi_*`). The operands of `==` and
     `in` are such parameters (`ex_eq`).
   - An element is an access as an element of the list is, so
     `print(a[0], xs)` only reads (`mx_two_elems`, `mx_elem_list`) and
     `f(a[0], a[1])` with a `mut` parameter is rejected (`mx_mut_two`). A
     number read before the call, `len(a)` or an `Int` for a `read`
     parameter, is none (`ex_fn_len2`, `ex_fn_int_span`).
   - `xs.extend(xs[1:])` is rejected for the same reason
     (`iv_extend_self`).
9. **Order.** The slice is a call, so it runs in step 1, with its bounds
   checked then: in `f(num(1), xs[2:9], num(8))` it fails before `num(8)`
   (`or_oob_*`). The receiver, the start, the end and the step are
   evaluated in that order, late getters among them after the calls
   (`or_parts`, `or_late_*`), and the length is read last:
   `xs[0:xs.pop()]` sees the shorter list (`hu_mutlist_in_index`). In
   `xs[a:b][i] = v` the slice runs before `v` (`or_store_*`). An element is
   read late, as a place is (`or_elem_*`, `or_seen_after_store`).
10. **Two errors.** The errors inside the parts of a slice come first, in
    the order of the text, then a part of the wrong type (`er_start_vs_end`,
    `er_type_vs_unknown`). `immutablePlace` comes before the assigned value
    (`er_imm_vs_*`), and `argumentExclusivity` after every argument fits
    (`er_excl_vs_later_misfit`). Invalid and uninitialized values are
    checked over the whole body, after everything else (`er_type_vs_uninit`,
    `er_excl_vs_inval`). When one call uses both, the invalid view is
    reported first, whichever is written first (`er_*_vs_inval`,
    `er_inval_vs_uninit`), and so it is for a `ref`
    (`qd_uninit_vs_inval_ref`).

The conversions to a view, its operators and members, and slices of other
types are in [view-types](../view-types/README.md).

## Not recorded

Some rejections have no error class yet, so their programs are listed here:

| Program | The compiler's error |
|---|---|
| a view returned, or assigned, where only one of another origin that cannot change its elements fits | invalid call to '\_\_init\_\_': lacking evidence to prove correctness |
| `var a: Span[Int, origin_of(xs)] = xs` | the same: a list's elements are not `xs` itself |
| `xs^[0:]`; `(xs^)[0:]` is accepted (`mx_xfer_recv`) | expected ']' in list expression |
| `s.fill(3)`, where `s: Span[Int, _]` is a parameter | invalid call to 'fill': lacking evidence to prove correctness |

A view taken through a function that returns part of its argument, with the
whole argument as its origin, goes wrong as a `ref` does: the compiler
misses the change of the list and the aliasing, and the program reads freed
memory. These are forms of the compiler bugs
[D-0034](../../../docs/conformance/compiler-bugs/d0034.json) and
[D-0035](../../../docs/conformance/compiler-bugs/d0035.json), whose drafts
hold a program of each.

## Tested by prediction

A script writes random functions of 5 to 9 statements: two lists and an
array of a struct that prints its copies and death, a `read` and a `mut`
parameter, views of them and of each other, stores, copies,
loops, calls, appends and branches. It applies rules 2 to 8 and the settled
ones to give every printed line, or the class of the first error. It was
written after the hand-written probes, and changed once, below.

- It gave every line of 320 random functions, each run on both values of
  its condition, and the result of 60 functions drawn with a chance of an
  error.
- On 90 functions picked for their predicted result, 18 of each class of
  error and 18 that change a list whose old view is never used again, it
  was wrong on two: a view that can change its elements, assigned to a
  variable of another origin that cannot, has the first error of the table
  above. With that corrected, 108 new functions of the same kinds, and of
  this one, all agree.

The `r_*` probes are 72 functions of a later seed: 36 accepted, and nine of
each error. Rules 1, 9 and 10, conditional expressions, nested lists and
fields rest on the hand-written probes alone. The scripts are in the project
files under `views/`.

## Probes

`NAME.cases.json` lists the body of `main` of each probe, and
`NAME.template` the declarations they share. `T` prints when it is made,
copied (a copy adds 100 to its number) and destroyed; `C` needs an explicit
copy and `M` can only move.

- No prefix, `el_`, `cp_`, `ty`: first programs, elements, copies, types.
- `bd_KIND_A_B`: the bounds A and B (`N` omitted, `m1` for -1) of a list
  `l`, an array `a` and a view `s`, each of three elements.
- `lf_`, `qd_`: lifetimes; `iv_`, `hu_`, `vm_`: invalidation; `ex_`, `al_`,
  `qi_`: aliasing; `mt_`: what can be changed, and views as parameters.
- `fr_`: references and views in a `for ref` loop over the same list.
- `li_`: list literals where a view is expected, with the functions that
  `literals.template` and `literals_order.template` declare.
- `or_`: order and raising; `er_`: two errors, and strided slices as values;
  `mx_`: mixes; `r_N`: random functions.
- `tr_`, `tf_`: transferred places that are sliced, indexed or passed; `dr_`: views on a
  line of their own; `sw_`: `swap_elements`, `reverse` and `copy_from` on
  elements that show their moves.
- `vv_`: views and pointers into a value that no variable holds, as in `K().v()`. The value lives until the last
  use of the view, which can only read it.
- `wq_`, `w_`, `wr_`, `ws_`, `wu_`, `wx_`, `wy_`: views and lists assigned to a variable that holds a view.
- `tn_`, `ct_`, `cu_`, `cn_`, `co_`, `cq_`: conditional expressions; `rv_`: `reversed`; `in_`: `in`; `so_`:
  `sort`; `lit_`: slices of literals.

## Status

Steps 1 to 3 of the loop are done: 1,147 probes here and in `view-types/`
are recorded at both of the suite's compiler settings, and the rule explains
each result. The model has the rule: it agrees on 1,098 of them. The others
are in the two folders' `behind.json`, each under the issue it waits for:

- structs with several getters
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)), and the types
  `ContiguousSlice` and `StridedSlice`, which need `import` (`sl_*`, `cv_*`);
- conditional expressions with a slice of a slice as an arm, with a view beside a
  whole list in an operand, or whose condition is a conditional expression
  itself (`ct_19`, `ct_21`, `cn_7`, `co_9`, #1753);
- lists of views (`hu_list_of_span*`), and `repr` of a view parameter with an
  open origin (`rp_5`, #1820);
- which of two errors of one call comes first (`er_uninit_vs_inval`,
  `qd_uninit_vs_inval_ref`, #1596);
- a store into what a getter gives by value (`mx_late_list_elem_store`, #1740);
- a view whose type names a whole variable as its origin (`cn_3`, `co_5`, `co_6`),
  the type `ImmutAnyOrigin` for a view, `Span[T, o]()`, `ref [s]` of a view
  parameter, and `origin_of(xs["element"])` in the type of a view (`wo_*`,
  `cv_ctor_empty`, `mt_ty_origin_interior`, `qd_ret_elem_span_self`, #1822);
- slices of a `range` (`sl_range`, `sl_rg_*`, #1599);
- a slice given to a value parameter (`sl_fn_6`, #1814).
