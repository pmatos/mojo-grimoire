# Feature: views whose type names their origin

A part of the views of a list (#1225)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). What a
view is, and which types it has, is in [views](../views/README.md) and
[view-types](../view-types/README.md).

## Rule

1. **`var a: Span[T, origin_of(xs[0])]` needs no value.** The type tells which
   elements `a` may show, so an assignment on every path before the first use is
   enough (`va_2`, `va_11`, `va_15`, `va_18`, `va_19`). Without one on every path it
   is `uninitializedUse` (`va_3`, `vb_14`). `Pointer[T, origin_of(x)]` is the same (`vb_2`).
   - A view whose type leaves the origin open, `Span[T, _]`, has nothing to take it
     from: with no value it is `invalidType` (`va_4`, `vc_1`, `vc_23`).
   - From then on `a` is a view as any other: it writes through, may be copied, passed
     and assigned another view of the same elements (`va_5`, `vb_9`, `vb_10`, `vc_4`).
2. **The type alone uses nothing.** `xs` dies as if `a` were not declared
   (`vb_16`, `vc_5`, `ve_*`), and may change before `a` has a value (`va_8`). With
   a value `a` keeps `xs` alive up to its last use (`vb_15`, `vc_6`, `vc_7`).
3. **The view of a list has the origin of its elements, `xs[0]`, that of an array the
   origin of the whole array.** `Span[T, origin_of(xs)]` fits no view of the list `xs`
   (`va_1`, `vf_2`), and for an array `xs` and `xs[0]` name the same (`va_17`, `vc_9`,
   `vg_4`).
4. **A value with another origin is an error of one of two kinds.**
   - A view is `typeMismatch` (`va_6`, `vb_1`, `vb_7`, `vg_5`), and so is an array that
     converts to one (`vf_4`, `vf_5`).
   - What an initializer makes a view is `unprovenConstraint`: a list (`vb_19`, `vc_10`,
     `vf_1`), a `String` and a literal of a text (`vc_11`, `vc_12`, `vf_7`, `vg_1`, `vj_*`).
     If the elements do not fit either it is `typeMismatch` (`vf_3`).
   - In a function the origin that the caller gives, that of a parameter `a: Span[T, _]`,
     is known to be equal to no other. `a = b` of two such parameters is
     `unprovenConstraint` (`vf_19`, `vg_6` to `vg_8`, `vg_10`); a whole list, which does
     not convert at all, is `typeMismatch` (`vg_9`).
5. **`ref r = p` of a place that holds a view is that place.** `p` may be a variable,
   a field, a part of a tuple or an element, or `o.value()`. `r = xs[1:]` gives `p`
   another view (`vc_4`, `vd_9`, `vd_10`, `vf_9`, `vf_10`), and `r[0] = 5` changes an
   element (`vf_20`, `vi_5`, `vk_1`). Such a place fits `ref s: Span[T, _]` and
   `mut s: Span[T, _]` too (`vd_2`, `vd_3`, `vd_6`, `vd_7`, `vf_17`).
   - A generic `ref x: T` takes the place itself as well. After `def g[T: AnyType](ref x: T)
     -> ref [x] T: return x`, `g(a) = xs[1:]` gives `a` another view (`vn_*`, `vq_2`), and
     two `mut` arguments that show the same elements are `argumentExclusivity` (`vq_6`).
6. **`h.v[i] = e` reads the view in between.** The calls in `i` run, then the view is
   read, and `h` dies if this is its last use, then `e` runs, and then the element is
   written, which `h` need not live for (`vk_1`, `vl_1` to `vl_5`). `h.v[i] += e` is the same.

## Probes

`late` holds declarations with no value (`va_`), `typed` those with and without one
(`vb_`), `uses` what else a program does with them (`vc_`), `held` references to a view
that a place holds (`vd_`, `vh_`, `vi_`, `vk_`), `returned_refs` those that a function takes
or returns (`vm_`, `vn_`, `vq_`), `deaths` when the variable that the type
names dies (`ve_`), `other_origins` values with another origin (`vf_`, `vg_`, `vj_`), and
`writes` when a write reads the view (`vl_`).

## Left

- Literals of a text as a view whose type names an origin, and lists of views, belong to
  the texts (#1820): `vf_7`, `vj_*`, `vc_16`.
- `vl_6` reads `r[f(0)]`, where the holder of the view dies after the call and not before
  (#1594).
