# Feature: containers of values that must be destroyed explicitly

A feature of the rule loop (#2051)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
what the library's containers do with elements whose type is not
`Deinitable`. Where a value is lost is the rule of
[explicit-destruction](../explicit-destruction/README.md#rule), which
these probes share.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **A container is as its elements are.** A list, an array, an `Optional`,
   a tuple, a `Dict`, a `Variant`, an `OwnedPointer` or an `ArcPointer` of
   values that are not `Deinitable` is not `Deinitable` itself, even when it
   is empty (`k_list_empty`, `k_list_nested`, `k_array`, `k_opt`,
   `k_tuple`, `k_dict_type`, `k_variant`, `k_owned`, `k_arc`). So it is lost
   where one of its elements would be, and a struct with such a field must
   opt out too or consume it (`k_list_field_lost`, `kc_opt_field_lost`,
   `kc_tuple_field`: `recursiveStruct`; `k_list_field`, `kc_field_not`).
   An array literal of such values has the type `Array` unless a type is
   given (`kc_infer_lit`).

2. **How one ends.** `c^.deinit_with(f)` hands each element in turn to `f`,
   the first to the last, and ends the container (`kl_with_take`,
   `k_array_with`, `k_opt_with`, `k_opt_with_none`, `k_owned_with`,
   `k_arc_with`). `f` is a function or a method of the element's type by its
   name that takes the element over and does not raise
   (`k_list_with_fn`; `k_list_with_raise`: `typeMismatch`); one that only
   borrows it loses it (`kl_with_borrow`). A tuple is unpacked, `var (a, b) = t^`
   (`k_tuple_unpack`, `k_tuple_unpack_lit`). A list may be emptied by
   `pop()` and then still needs its end (`kl_while_pop`,
   `kl_while_pop_lost`), and what `pop()` or `take()` gives is a value of
   its own (`kl_pop_lost`, `k_opt_take`).

3. **Methods.** One that only moves elements takes them: `append`, `insert`,
   `extend`, `pop`, `swap_elements`, `reverse` (`kl_append`, `kl_insert`,
   `kl_extend`, `kl_pop`, `kl_swap`, `kl_reverse`), and so do reading an
   element in place and `len` (`kl_index`, `kc_array_read`). One that
   destroys or copies an element is `violatedConstraint` (`kl_clear`,
   `kl_shrink`, `kl_copy`, `kc_opt_or_else`), and so is a `for` over the
   list or the array (`kl_for`, `kl_for_ref`, `kc_array_for`). Storing over
   an element loses the old one (`kl_set`, `kc_array_set`), and returning a part
   of a tuple or a list loses the rest (`kc_tuple_return_part`, `kl_return_part`); a field of it
   may be stored (`kl_field_set`). A `Set` of such elements has neither `add`
   nor `clear`, and needs its end like a list (`ks_set_add`, `ks_set_clear`,
   `ks_set_lost`, `ks_set_borrowed`). An element cannot be moved out by `^`
   (`kl_elem_move`, `kl_elem_close`, `kc_tuple_elem`:
   `transferFromElement`).

## Status

`behind.json` lists the probes on which the model is behind.
