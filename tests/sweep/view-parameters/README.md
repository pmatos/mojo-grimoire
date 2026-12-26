# Feature: `ref` and `mut` parameters that take a view

A part of the views of a list (#1225)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). What a
view is, and what a `read` parameter `s: Span[T, _]` takes, is in
[views](../views/README.md) and [view-types](../view-types/README.md).

## Rule

1. **`ref s: Span[T, _]` converts nothing.** It takes a view: a variable, a
   slice, `Span(xs)`, or what a call gives. A list, an array or a `String` is
   `typeMismatch`, before any use of a variable with no value (`rp_rf_*`).
   - A list literal is `noMatchingInit` when every element converts to the
     view's as an argument would, after the misfits of every other argument
     (`rs_lit_kw*`, `rt_l*`, `gl_*`). An empty one, one with an element that
     does not convert, and any for a `Span[mut=True, T, _]` is `typeMismatch`
     (`rp_emp`, `rs_lit_s`, `rp_rw_lit`, `gl_8` to `gl_12`).
   - A string literal does fit `ref s: StringSpan` (`rp_st_*`).
2. **`mut s: Span[T, _]` takes a variable that may be assigned another view**: a
   local one, or a `var` or `mut` parameter, also through a `ref` to it, and
   whatever its elements allow. A slice, `Span(xs)`, the result of a call, a
   `read` or a `ref` parameter, and the name that a loop gives to a view are
   `immutablePlace` (`rp_mu_*`, `rr_th_*`, `lo_*`). That of a `for var`
   loop is a variable, which fits (`lo_var_text`). A list is `typeMismatch`, and so is
   a variable whose view only reads for `mut s: Span[mut=True, T, _]` (`rr_ro_*`).
3. **`mut=True`.** The function may change the elements of
   `ref s: Span[mut=True, T, _]`, and may not assign `s` (`rr_ref_set*`,
   `rr_ref_asg*`). The caller must give a view that may change them, and a view
   of a temporary never may (`rs_rwr*`, `rs_rw_*`, `rt_t*`).
4. **A `read` view parameter has no place in memory**, so `ref r = s` is
   `escapingReference` (`rs_rf_read`, `rs_rfw_read`); a `ref` one has. As the
   parameter may not be given another view, `r` may not either, and does not
   fit a `mut` parameter: `immutablePlace` (`rs_rf_ref`, `rb_*`).
5. **A view that the caller decides about counts as one that may change its
   elements.** In a function with a parameter `s: Span[T, _]` or
   `ref xs: List[T]`, nothing says whether the elements of `s` or `xs[:]` may
   change. The function may not change them, but `print(s[0], s)`, `f(s, s)`,
   `String(s, s[0])` and `s.write(v, v[0])` are `argumentExclusivity` (`ru_*`,
   `rs_pel*`, `rt_s*`). `Span[mut=False, T, _]` and `StringSpan` say that they do not
   (`ru_imm`, `rs_peli_*`, `rs_pelt_*`). `==`, `len`, the holes of a t-string, and elements passed
   by value change nothing (`ru_eq*`, `ru_one`).
   - The methods that change elements are refused. `reverse`, `copy_from` and
     `swap_elements` are `typeMismatch`, as for any view that only reads. `fill`
     is `unprovenConstraint` here, and `violatedConstraint` where the elements are
     known not to change (`rw_*`).
6. **A generic `ref x: T`** takes a view as any other value (`ge_ref`).
7. **Overloads.** `MutSpan[T, _]` is `Span[mut=True, T, _]`, and `ImmSpan[T, _]`
   is `Span[mut=False, T, _]`. A view fits `Span[T, _]` as it is. It fits
   `MutSpan` as it is when it may change its elements, and not at all
   otherwise. It fits `ImmSpan` as it is when it only reads, and as a converted
   value otherwise. `Span[T, _]` leaves open whether the elements may change, so
   the other one wins a tie (`ov_*`).

## Probes

`arguments` holds the kinds of arguments by the kind of parameter (`rp_`), `uses`
what the function does with the parameter (`rr_`), `changing` parameters that hold
elements or views of several types (`rs_`), `twice` views given to one call twice
(`ru_`), `literals` literals and texts (`rt_`), `methods` the methods that change
elements (`rw_`), `zipped` loops over `zip` (`rv_`), and `generic` type parameters
(`ge_`) and names of loops (`lo_`). `given_literals` holds literals for each kind of
parameter (`gl_`), `rebound` references to a parameter (`rb_`), and `overloads`
two functions of one name, by what is given and by the two types (`ov_`; `S`, `M`,
`I` for the three views and `L` for `List`).

## Left

The model agrees with 515 probes. The others wait for:

- `zip` over two `ref` views that the caller decides about (`rv_zip_refs`, #1825);
- lists of views that change their elements (`lo_lit_*`, #1820);
- `-> ref[s] Span[T, s.origin]` of a call that is itself an argument that may be changed (`rr_pf_m`, `rr_pf_mw`, #1822);
- views as arguments of `format` (`rt_s9`, #1820).
