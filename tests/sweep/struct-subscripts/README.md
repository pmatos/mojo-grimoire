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
- `i198_*`: the examples of #198, folded into the feature.

## Status

The model agrees with 32 of the 116 probes, and `behind.json` lists the
other 84. On most of them the model rejects a part of a late subscript as
`notAList`; a member of a call that returns a value is a place in a
temporary since the model step of
[members-places](../members-places/README.md).
