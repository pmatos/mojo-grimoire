# Feature: a statement that only names a place

Part of the feature of #1582
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
runs of `s[i]` on a line of its own.

## Rule

1. **`s[i]` alone calls no getter when the struct of `s` has a `__setitem__`
   beside its `__getitem__`**, and the getter's error is not raised (`np_raise_`,
   `np_e_raises`). `s[i].field` alone is the same (`np_mem`), and so are
   parentheses (`np_paren`). A `Dict` is such a struct (`np_dict`).
2. **What the indices compute still runs**, the container's own indices first: an
   operation is evaluated, and its value dies before the next one runs (`np_call`,
   `np_dtmp`).
3. **A variable, a constant, a transfer, or another such subscript in the index is
   no use at all**: a value may be missing or moved away already, it dies after
   its last real use, and `x^` moves nothing (`np_e_unin`, `np_dvar`, `np_vxfer`,
   `np_nest`). A getter that takes its index as `ref`, as that of `Dict` does, is
   given a subscript's value, so the inner getter runs (`np_dnest`).
4. **Everything else reads**: a struct with a getter only, a list, an array, a
   view, a pointer (`np_only`, `np_list_`), `s.__getitem__(i)` (`np_meth`),
   `_ = s[i]` (`np_disc`) and an operand of any operator (`np_plus`).
5. **The errors of the types stay** (`np_e_badty`).

## Probes

`getters1.template` has the structs with `Int` and struct indices, by value and by
reference, and `getters2.template` those with two indices. `np_e_*` are programs with
errors or values that are missing.

## Status

The model agrees with 95 of the 103 probes. The others are in `behind.json`: a
subscript with several indices is no place in the model yet (`np_two`, `np_u2*`),
nor is a chain of such subscripts (`np_ch`).
