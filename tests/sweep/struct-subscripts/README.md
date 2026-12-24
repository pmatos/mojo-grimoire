# Feature: a struct's subscript as a place

Part of the feature of #1599
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
in a folder of its own so that each list of probes stays small. The rule is
in [members-places](../members-places/README.md), whose points 4 and 5 are
about these programs: what `r[i]`, `r[i].n` and `r[i].t.n` do when `r` is a
struct with `__getitem__`, `__setitem__` or both.

## Probes

`late.template` holds the declarations that `late_1.cases.json` and
`late_2.cases.json` share; `T` and `H` are those of members-places.
`r[i]` is a `T` and `q[i]` an `H`, both late subscripts, with a getter and
a setter.

- `p_late_*`: the whole subscript or a field of it given to each kind of
  use; `p_get_*`, `p_setonly_*`: a subscript with a getter or a setter
  only; `p_int_*`: one that gives an `Int`; `p_ref_*`, `p_refset_*`: a
  getter that returns a reference, without and with a setter.
- `k_late_*`: fields of a late subscript at each depth, and a late
  subscript inside another.
- `w_*`: whether the value or the subscript is read first in a store.
- `q_late_*`: static methods, copies, references and `M`, a type that
  cannot be copied; `e_late_*`: errors.
- `r_late_0` to `r_late_4`: random programs that the rule predicted, eight
  functions each.
- `g_*`, `n_*`, `x_*`: reading a part of what a getter gives, next to other
  operands that print. They share `getters.template`: `q` has a late
  subscript with a `UInt32` index, `g` a getter with a `String` index, `s` a
  getter that changes it, `r` one that returns a reference, and `o`, `w`, `k`
  and `m` give something that has a subscript itself. `g_*` is one form each,
  `n_*` a subscript of a subscript, and `x_*` are random programs.
- `w` and a letter: changing a part of what a getter gives (rule 5), all from
  `writes.template`. `wa_*` and `wb_*` are assignments, `op=` and `mut`
  arguments next to other operands; `wc_*` getters and setters that raise, or
  take two indices or a `String`, conversions, and subscripts inside other
  places; `wd_*` getters that return a reference, converted arguments, and
  subscripts of values; `we_*`, `wf_*`, `wh_*` and `wi_*` unpacking; `wg_*`
  tuple literals that read such parts; `wj_*` a late getter in an index; and
  `wx_*` random programs; `wk_*` stores into a subscript of a subscript.
- `wl_*`: list literals with a part of a late subscript and a whole one. Those
  of `writes_12` are stored in a late subscript. In `literals.template` the end
  of the name says where the literal stands: `_var` an annotated variable,
  `_arr` one without a type, `_arg` and `_own` an argument, `_fld` a field and
  `_nst` another literal.
- `wv_*` and `wt_*`: a getter and a setter that take the index as a `var`
  parameter (`consumed.template`), and the types of index for which that
  matters (`consumed_types.template`).
- `wm_*` and `wo_*`: subscripts with two indices, or with one by keyword.
  `wm_*` (`indices.template`) are the forms above on `m[i, j]`; `wo_*`
  (`indices_order.template`) compare one index with two where a conversion, a
  conditional or a store has an order. `wm_c_*` and `wm_b_*` copy, transfer,
  bind and pass `m[i, j]`, and in `wm_m_*` a setter takes its index `mut`.
- `wr_*`: `ref h = q[i]`, for getters that give a value or a reference
  (`references.template`), and `wq_*`: getters with two indices that return a
  reference (`by_reference.template`).
- `wn_*`: `w[i] op= v` (`in_place.template`). The name gives the type of the
  element, `v`, `r` or `i` for a getter that gives a value, a reference, or one
  that may not change, `1` or `0` for a setter or none, and the number of
  indices.
- `wy_*`: a whole `s[i]` or `s[i, j]` beside other operands
  (`whole.template`).
- `d_*`: members of the elements of a dictionary, with `Int`, `UInt32` and
  `String` keys (`dictionaries.template`).
- `i198_*`: the examples of #198, folded into the feature.

## Status

The model agrees with 1,205 of the 1,242 probes, and `behind.json` lists
the other 37. It reads and changes a part of a late subscript as rules 4 and 5
say, with one index or several. The others wait for more of the language:
static methods called through a value, `-> ref [self.f]`, and a part moved out
with `^`. A few are rare forms of rule 5: keywords whose effects stand in
another order than the parameters (`wm_r_kn`, `wm_w_kn`), a pattern that
assigns to an element of a list in a late subscript, a `for` whose target is
a part of one, and a tuple literal inside another.
