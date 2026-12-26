# Views: conversions, members and other slices

The second half of the probes of [slices that give a view](../views/README.md)
(#1225): what converts to a view, its operators and members, and slices of
values other than lists. The rule for the views themselves is in that
README, and this page adds to it.

1. **What converts to a view.** A parameter, or a declared variable, of type
   `Span[Int, _]` takes a view, a `List`, an `Array` and a value of these. A
   parameter also takes a literal (`../views/spannote`, `cv_arr_*`,
   `cv_list_annot*`). The temporary lives as long as the view, also when the
   parameter is `var` or a call returns a part of it (`../views/li_var`,
   `../views/li_part*`). `Span(xs)` does the same by hand
   (`cv_ctor_*`, `op_to_span`). The type of the elements must be the same:
   an `Int` list is no `Span[Float64, _]` (`mt_ty_float`).
   - A literal takes the type of the elements: `[7, 8]` fits a
     `Span[Float64, _]`, and `["a"]` a `Span[String, _]`. It converts
     nothing else: `[True]` for `Int` and `[1, None]` for `Optional[Int]` are
     `typeMismatch`, and so are an empty literal and one for a
     `Span[mut=True, Int, _]` (`../views/li_*`). A literal of literals makes
     lists ([viewed-literals](../viewed-literals/README.md)).
   - The list of a literal is made once every argument of the call is
     evaluated, parameter by parameter, and it reads the places among its
     elements then: after `var x = 1`, `f([x], up(x))`, where `up` adds 1 to
     `x`, shows `[2]`, as it does for a `List` parameter (`../views/li_late*`).
     So it dies before the lists that calls among the arguments made, which
     die the last made first (`../views/li_two*`, `../views/li_call_two`).
   - No variable takes a literal: `var a: Span[Int, _] = [1, 2]`, and
     `a = [1, 2]` for a view `a`, are `noMatchingInit` (`../views/li_bind*`,
     `../views/li_assign*`, `../views/rebind_list`). Neither does a parameter
     written `ref`, which takes only a view (`../views/li_ref*`,
     [view-parameters](../view-parameters/README.md)).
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
   view `s`, or `ImmutAnyOrigin`. `Span[Int, o]()` is an empty view for any
   origin `o`, and so is `{}` where that type is expected, but `Span[Int, _]()`
   and `Span[Int]()` are `noMatchingInit` (`wo_e_*`, `ev_*`). Nothing but a view of
   any origin converts to one: `var a: Span[Int, ImmAnyOrigin] = xs` is
   `unprovenConstraint`, and as an argument `xs` is `typeMismatch` (`ev_cv*`).
   One that may change the elements converts to one that may not, and a view of memory that never
   changes to one of any origin (`ew_m*`, `ew_stat`, `ew_anst`). Each use of a
   view of any origin that reads it keeps every variable alive up to there, but
   a copy of it does not (`ev_dead*`, `ew_loop`, `ew_eq`, `ew_copy`). `Span[Int]` alone is `arityMismatch`, and `Span[Int, _]` as a
   result is `invalidType` (`mt_ty_*`). A parameter of type `Span[Int, _]`
   cannot change its elements, as the callee does not know that it may; one
   of type `Span[mut=True, Int, _]` can, and takes only a view that can
   (`../views/mt_arg_*`).
3. **Overloads.** An exact type wins over a conversion: of `Span[Int, _]`
   and `List[Int]`, a list takes the second and an array the first; an array
   literal takes `List` or `Array` when one is there (`../views/mx_ov*`). Between
   the kinds of views, [view-parameters](../view-parameters/README.md) has the rule.
4. **Operators.** `==` and `!=` compare the lengths and the elements, with a
   view, a list, an array or a literal on either side, and `in` searches;
   the elements must allow it, else `noMatchingMethod` (`op_*`, `cv_eq_*`,
   `cv_in_T`). `not`, `if` and `while` test whether it has elements
   (`cv_if_span`). `print` writes it as a list, when its elements can be
   printed, else `notPrintable` (`cv_print_T`). No other operator is
   declared: `missingMethod`.
   - A view on the right of an operator that a list or an array has, such as
     `l + l[:]` or `a < a[0:1]`, is `typeMismatch`: it converts to neither. An
     operator that they do not have is `missingMethod` (`oa_*`).
   - `l.copy()`, `l^` and a list that a call returns become views beside a
     view, as arguments do (`oe_*`).
   - `repr(a)` names the type with whether the view may change its elements:
     `Span[mut=True, SIMD[DType.int, 1]]([Int(1), Int(2)])`, and `mut=False` for a
     view of a list that cannot be changed there (`op_repr`, `rp_*`).
   - A conditional expression of a view of one list and another list has no
     type: `typeMismatch`, also as what a loop runs over (`ca_*`).
5. **Members.** A view has no member that changes a length, such as `append`:
   `unknownAttribute`. The methods that change elements, `fill`, `reverse`,
   `copy_from` and `swap_elements`, do so through the view (`mb_*`).
   - `fill(v)` copies `v` into each element, destroying the old one first,
     and `v` dies at the end. `copy_from(b)` does the same element by
     element, and takes a view, a list or a literal of the same length.
     Both also work on a type that needs an explicit copy.
   - `reverse` is declared for number elements only, else `typeMismatch`.
   - `swap_elements(i, j)` moves the element `i` aside, `j` to the place of `i`,
     and the first one to the place of `j`, so it copies and destroys nothing
     (`../views/sw_*`). It is declared `raises`, so a call needs a handler, and
     raises when an index is greater than the length (`../views/sw_out_*`).
   - On a view that cannot change its elements, `fill` is
     `violatedConstraint` and the other three are `typeMismatch`.
   - `reversed(a)`, `enumerate(a)` and `sort(a)` work on a view.
   - `unsafe_get(i)` is the element `a[i]` itself, to read, change or refer to.
     `i` is any integer type, and nothing looks at whether it is in the view
     (`ug_*`).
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
7. **Names of the element type.** `Span[Byte, _]` is `Span[UInt8, _]`, and
   the same holds for the target of a `Pointer`. If the program declares a
   struct with the name of a built-in type, such as `UInt8`, the name means
   that struct there too (`mt_name_*`).
8. **Other types.** A slice of a tuple or a `range` is `typeMismatch` (`sl_rg_*`),
   of an `Optional` `arityMismatch`, of `None` `notAList`. After the name of a
   function or a type, a slice gives a parameter, as an index does: with none
   declared, `num[0:1]` is `arityMismatch` (`sl_fn_*`). A slice whose getter
   takes only an `Int`, as those of `Int`, `Float64` and many structs do, or
   whose parts do not fit a `Slice`, has an error with no class yet: "value
   passed to 'i' cannot be converted from slice literal to 'Int'". It is not
   recorded.
9. **`StringSpan[ImmStaticOrigin]`** is `StaticString`: as a type, as what a call makes, in a list of parameters and for
   `reflect` and `conforms_to`, under its old name `StringSlice` too (`st_*`). A text is no
   `StringSpan[ImmUnsafeAnyOrigin]`: `st_any` is `unprovenConstraint`.

## Not recorded

`swap_elements` with an index equal to the length, or a negative one, and
`copy_from` with a view of another length, read and write outside the view in
the default build, and fail with `-D ASSERT=all`. The first is a likely library
bug, as the method is declared `raises` and does not raise there:
[issue-1225.json](../../../docs/conformance/compiler-bugs/issue-1225.json).
The pointers and the members named `unsafe_`, but for `unsafe_get`, are left out too.

## Probes

`cv_` conversions, `op_` operators, `mb_` members, `ug_` `unsafe_get`, `mt_ty_` written types, `mt_name_` other names of the element type,
`sl_` slices of structs and other types, and slices with other bounds, `st_` the long name of `StaticString`.
