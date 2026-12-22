# Views: conversions, members and other slices

The second half of the probes of [slices that give a view](../views/README.md)
(#1225): what converts to a view, its operators and members, and slices of
values other than lists. The rule for the views themselves is in that
README, and this page adds to it.

1. **What converts to a view.** A parameter, or a declared variable, of type
   `Span[Int, _]` takes a view, a `List`, an `Array`, a value of these and an
   array literal; the temporary lives as long as the view (`../views/spannote`,
   `cv_arr_*`, `cv_list_annot*`). `Span(xs)` does the same by hand
   (`cv_ctor_*`, `op_to_span`). The type of the elements must be the same:
   an `Int` list is no `Span[Float64, _]` (`mt_ty_float`).
   - The conversion borrows the list as the slice `xs[:]` does, so it can
     change the elements when the list can be, it is made invalid by a
     change of the list, and it counts in aliasing (`cv_ctor_append`,
     `../views/ex_conv_*`).
   - `Span(a)` of a view `a` gives one that cannot change its elements
     (`cv_ctor_ty_span`).
   - Nothing converts back: a view is no `List[Int]` (`mt_ty_list_*`).
     `List(a)` copies the elements into a new list (`mt_ty_list_ctor*`).
2. **The type as written.** The origin must be given, inferred with `_`, or
   named by a place: `origin_of(xs[0])` for a list `xs`, `s.origin` for a
   view `s`. `Span[Int]` alone is `arityMismatch`, and `Span[Int, _]` as a
   result is `invalidType` (`mt_ty_*`). A parameter of type `Span[Int, _]`
   cannot change its elements, as the callee does not know that it may; one
   of type `Span[mut=True, Int, _]` can, and takes only a view that can
   (`../views/mt_arg_*`).
3. **Overloads.** An exact type wins over a conversion: of `Span[Int, _]`
   and `List[Int]`, a list takes the second and an array the first; an array
   literal takes `List` or `Array` when one is there (`../views/mx_ov*`).
4. **Operators.** `==` and `!=` compare the lengths and the elements, with a
   view, a list, an array or a literal on either side, and `in` searches;
   the elements must allow it, else `noMatchingMethod` (`op_*`, `cv_eq_*`,
   `cv_in_T`). `not`, `if` and `while` test whether it has elements
   (`cv_if_span`). `print` writes it as a list, when its elements can be
   printed, else `notPrintable` (`cv_print_T`). No other operator is
   declared: `missingMethod`.
5. **Members.** A view has no member that changes a length, such as `append`:
   `unknownAttribute`. The methods that change elements, `fill`, `reverse`,
   `copy_from` and `swap_elements`, do so through the view (`mb_*`).
   - `fill(v)` copies `v` into each element, destroying the old one first,
     and `v` dies at the end. `copy_from(b)` does the same element by
     element, and takes a view, a list or a literal of the same length.
     Both also work on a type that needs an explicit copy.
   - `reverse` is declared for number elements only, else `typeMismatch`.
   - `swap_elements` moves, so it copies and destroys nothing. It is
     declared `raises`, so a call needs a handler.
   - On a view that cannot change its elements, `fill` is
     `violatedConstraint` and the other three are `typeMismatch`.
   - `reversed(a)`, `enumerate(a)` and `sort(a)` work on a view.
6. **A struct's own slices.** `p[a:b]` calls a `__getitem__` that takes a
   `Slice`, for both kinds of slice, a `ContiguousSlice` or a
   `StridedSlice`; the last two are imported from `std.builtin.builtin_slice`.
   With the two of them, the kind of the slice decides, and with `Slice`
   beside one of them the call is `ambiguousCall` (`sl_*`). A `__setitem__`
   with a `Slice` makes it assignable (`sl_setter`).
   - `slice(0, 2)` and `Slice(0, 2)` are values. `xs[s]` with a `Slice`
     gives a new list, and is `noMatchingMethod` for an array
     (`sl_slice_*`); with a `ContiguousSlice` it gives a view
     (`sl_cslice_*`).
7. **Other types.** A slice of a tuple or a `range` is `typeMismatch`, of an
   `Optional` `arityMismatch`, of `None` `notAList`. A slice whose getter
   takes only an `Int`, as those of `Int`, `Float64` and many structs do, or
   whose parts do not fit a `Slice`, has an error with no class yet: "value
   passed to 'i' cannot be converted from slice literal to 'Int'". It is not
   recorded.

## Not recorded

`swap_elements` with an index out of range, and `copy_from` with a view of
another length, read and write outside the view in the default build, and
fail with `-D ASSERT=all`. The first is a likely library bug, as the method
is declared `raises` and does not raise:
[issue-1225.json](../../../docs/conformance/compiler-bugs/issue-1225.json).
The pointers and the members named `unsafe_` are left out too.

## Probes

`cv_` conversions, `op_` operators, `mb_` members, `mt_ty_` written types,
`sl_` slices of structs and other types, and slices with other bounds.
