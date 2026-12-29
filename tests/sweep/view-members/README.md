# Feature: the members of a view

A feature of the rule loop (#1225)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
`s.NAME` is for a view `s`, a `Span`, and what the methods that no other folder
covers do. How views are made, how long they live and what they change is in
[views](../views/README.md), and the types that views have as parameters in
[view-types](../view-types/README.md).

In one sentence: every name of `Span` is a method, a type, a constant or a
stored part, which decides the error of a wrong use, and its methods
change the elements but never the view.

## Rule

### Names

1. **A method without its call** is `unsupportedBoundMethod`, also in `var m =
   s.fill` and `ref m = s.fill`, and `ambiguousCall` when several methods have
   the name: `__getitem__` and `__init__` (`vb_*`, `so_bound_*`, `vf_11`).
   Where a value of another type is expected, as in `print(s.as_imm)`, it is
   `typeMismatch` (`vb_print_as_imm`, `vf_14`), and `s.as_imm^` is
   `transferFromElement` (`vf_10`). Such a method needs what it needs in a
   call: `_ = s.unsafe_assume_init` is `violatedConstraint`
   (`vb_unsafe_assume_init`).
2. **Types and constants**: `T`, `Immutable`, `IteratorType`,
   `IteratorOwnedType`, `device_type`, `origin`, `mut` and the three flags
   `__unsafe_is_trivially_*`, which are `True` for elements of any type
   (`vf_1`, `vf_2`). `_ = s.T` does nothing, `print(s.T)` is `notPrintable`
   and `var t = s.Immutable` is `typeAsValue` (`vf_4`, `vf_6`, `vf_7`).
   `s.__init__(…)` makes a new view, with no elements where it has no argument, and leaves `s`
   as it is. So does an `Optional` (`sn_init_d`, `init1_*`).
   `s.T` is a type like any other: `var x: s.T = 3`, `s.T(4)` (`so_T_1`,
   `vf_3`). `s.mut` says whether the view can change its elements (`vf_5`).
3. **None of them can be assigned**: `immutablePlace` (`vb_set_*`, `vf_8`,
   `vf_9`, `vf_12`, `vf_13`). The two stored parts `_len` and `_data` can
   (`vb_set__len`), and the view is another one afterwards: `s._len = 1`
   leaves one element, and `s._data = p` moves the view (`vp_n*`, `vp_d*`).
   `s._len` is `len(s)`, `s._data` is `s.unsafe_ptr()`, and `s.as_ref()` is
   the pointer to the first element, which an empty view gives too (`vp_r*`).
4. **Any other name** is `unknownAttribute`, the methods of `List` included:
   `append`, `index`, `sort` (`vb_append`, `sn_sort`, `sq_17`). The names of
   `Span` are no names of `List` either: `l.as_imm()`,
   `l.unsafe_subspan(…)` and `l.binary_search_by(…)` are `unknownAttribute`
   (`sq_4`, `sq_8`, `sq_20`).

### Methods

5. **`s.as_imm()`** is a view of the same elements that only reads. It has the origin
   of `s`, so it fits wherever a view that only reads is
   expected, and nowhere else (`sq_9` to `sq_13`).
6. **`s.unsafe_subspan(offset=a, length=n)`** is `s[a:a + n]` without a
   check of the bounds. Both arguments need their names, and they run in the
   order in which they are written (`so_sub_*`, `sq_7`, `sr_17` to `sr_19`).
7. **`s.unsafe_swap_elements(a, b)`** exchanges two elements with three
   moves, the first element out of the list first, and checks no bounds. With `a ==
   b` nothing moves (`so_us_1`, `sr_10`, `sr_11`). A view that only reads is `typeMismatch` (`sq_15`), where
   `fill` is `violatedConstraint` (`sq_13`).
8. **`s.binary_search_by(f)`** gives an `Optional[Int]`: the index of an
   element for which `f` gives 0. `f` takes an element by `read` and
   gives an `Int`: negative when the element is before the one looked for. It asks
   `f` about a fixed sequence of elements, whatever `f` answers: with `n`
   elements left from `first` on, and `h = n // 2`, it asks about `first + h - 1`,
   goes on at `first + h` if the answer is negative, and keeps `n - h`
   elements, until one is left. It then asks about that one, a second time if
   need be, and finds it only if the answer is 0. An empty view asks nothing
   (`so_bs_1`, `sq_1` to `sq_5`, `sr_1` to `sr_3`).
   - `f` is the name of a function, a closure or a `lambda` (`sr_7`). A
     variable that holds a function, a function that raises, one that takes
     its argument by `mut` or `var`, or one of other types is `typeMismatch`
     (`so_bs_3`, `so_bs_4`, `sq_6`, `sr_4` to `sr_6`, `sr_8`, `sr_9`).
9. **`s.__reversed__()` and `s.__iter__()`** are the iterators that
   `reversed(s)` and `iter(s)` give, in a loop and as values (`so_rev_1`,
   `sq_21`, `sr_12` to `sr_16`). On a line of its own, neither is an error.

### Loops

10. **`for x in s` only reads**: `x += 1` is `immutablePlace`, for a view, a
    list and an array, forwards and with `reversed` (`ss_1` to `ss_3`,
    `ss_8`, `ss_10`, `ss_11`, `ss_13`, `sr_14`, `sr_16`). `for ref x` changes
    the elements, and `for var x` a copy (`ss_4` to `ss_7`, `ss_9`, `ss_12`).
11. **`s.__merge_with__[T]()`** needs the type of the view to merge with. No
    argument can give it, so the call without it is `arityMismatch`, with an argument
    or without (`sn_merge_with_d`, `mw_w0`, `mw_w1`, `mw_w5`).

## Probes

`NAME.cases.json` lists whole programs.

- `vb_NAME`: `_ = s.NAME`; `vb_set_NAME`: `s.NAME = 1`; `vb_print_NAME`.
- `sn_NAME`: `s.NAME()` on a line of its own.
- `so_`, `sq_`, `sr_`: what the methods do; `ss_`: loops; `vf_`: constants
  and types; `vp_`: the parts `_len`, `_data` and `as_ref()` of a view;
  `vk_`: the constant `mut`.

The names of `vb_` were found by compiling `_ = s.NAME` for 716 names
of the library.

## Status

Steps 1 to 5 of the loop are done: the model agrees on 234 of the 270 probes.
The others are in `behind.json`, each under the issue it waits for:

- `unsafe_origin_cast`, `as_ref` of an empty view, and the errors of wrong
  arguments of `as_ref` and wrong values of `_len` (#2501);
- `s.__merge_with__[type_of(t)]()`, which the model rejects (`mw_g1`, `mw_g2`, #2501), and its
  errors in two wrong calls (`mw_g3`, `mw_g4`, #2501);
- `apply` and `count`, which take functions of vectors (#1813);
- the constant `mut` of a view whose type does not say it, as that of `Span(xs)` (#2501);
- `device_type` as a call and `get_type_name` (#2501), and the class
  of the error for `unsafe_assume_init` (`vf_15`, #2501);
- `__init__` called on a value of another type (`init1_b*`), under the issue of the type.
