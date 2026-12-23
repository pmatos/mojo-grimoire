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
- `d_*`: members of the elements of a dictionary, with `Int`, `UInt32` and
  `String` keys (`dictionaries.template`).
- `i198_*`: the examples of #198, folded into the feature.

## Status

The model agrees with 237 of the 291 probes, and `behind.json` lists the
other 54. It reads a part of a late subscript as rule 4 says. Most of the
others change one (rule 5), which the model rejects as `immutablePlace` or
`notAList`, or move a part out with `^`, which it leaves out of the subset.
