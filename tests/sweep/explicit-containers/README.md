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
   a tuple, a `Dict`, a `Set`, a `Deque`, a `LinkedList`, a `Variant`, an `OwnedPointer` or an
   `ArcPointer` of
   values that are not `Deinitable` is not `Deinitable` itself, even when it
   is empty (`k_list_empty`, `k_list_nested`, `k_array`, `k_opt`,
   `k_tuple`, `k_dict_type`, `k_variant`, `k_owned`, `k_arc`, `en_*_lost`, `ed_dict_lost`).
   With a type parameter, only its bounds count (`en_*_bound*`). So it is lost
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
   (`k_list_with_fn`; `k_list_with_raise`: `typeMismatch`), or a closure, which may keep variables (`cl_*`, and `ce_*` for
   values that must be destroyed by a call) but not raise (`cl_*_err`). It is no variable or compile-time parameter `g: def(var L) thin -> None` that
   holds a function (`ef_*`, `nm_g*`). A parameter `g: F` with `F: def(var L) -> None` does (`nm_g7`, `nm_g8`). One that only borrows it loses it (`kl_with_borrow`, `ce_*g`, `en_*_read`,
   `eh_*_read`), unless the element can be destroyed, which then happens after each call
   (`en_*_T_see`). The last
   `ArcPointer` to a value alone calls `f` (`en_arc_two`, `en_arc_keep`). A `Dict` gives `f` each key with its value, in
   the order of its entries, and a `Set` each element, in the order of its hash table
   (`ew_dict_end`, `ew_set_many`); each of the two may be taken or borrowed
   (`ew_dict_half`, `ew_dict_look`). A tuple is unpacked, `var (a, b) = t^`
   (`k_tuple_unpack`, `k_tuple_unpack_lit`): its own `deinit_with` takes no function of one type
   (`k_tuple_with`, `nm_t*`). `deinit(x)` of such a value is a `typeMismatch` (`nm_d1`, `nm_d2`), and a tuple
   literal takes only values that can move (`nm_m*`). A list may be emptied by
   `pop()` and then still needs its end (`kl_while_pop`,
   `kl_while_pop_lost`), and what `pop()` or `take()` gives is a value of
   its own (`kl_pop_lost`, `k_opt_take`).

3. **Methods.** A `Deque` of such elements is made from them alone, as `Deque(a, b)`: with an argument by
   keyword it is `noMatchingInit` (`eh_dq_*`). One that only moves elements takes them: `append`, `insert`,
   `extend`, `pop`, `swap_elements`, `reverse` (`kl_append`, `kl_insert`,
   `kl_extend`, `kl_pop`, `kl_swap`, `kl_reverse`), and so do reading an
   element in place and `len` (`kl_index`, `kc_array_read`). One that
   destroys or copies an element is `violatedConstraint` (`kl_clear`,
   `kl_shrink`, `kl_copy`, `kc_opt_or_else`), as `append`, `extend` and `insert` of a `Deque` do,
   which may drop one at its other end (`em_dq_*`), and so is a `for` over the
   list or the array (`kl_for`, `kl_for_ref`, `kc_array_for`). Storing over
   an element loses the old one (`kl_set`, `kc_array_set`), and returning a part
   of a tuple or a list loses the rest (`kc_tuple_return_part`, `kl_return_part`); a field of it
   may be stored (`kl_field_set`). A `Set` of such elements has neither `add`
   nor `clear`, and needs its end like a list (`ks_set_add`, `ks_set_clear`,
   `ks_set_lost`, `ks_set_borrowed`). When they can be copied it can be copied and compared, by `==`, `<=`,
   `issubset` and others, but it has no method that may drop an element: `remove`, `discard`, `update`, `|`, `&`,
   `-`, `^` and their named forms are `violatedConstraint`, and for a type parameter `unprovenConstraint` (`se_*`). An element cannot be moved out by `^`
   (`kl_elem_move`, `kl_elem_close`, `kc_tuple_elem`:
   `transferFromElement`).

## Status

`ends.template` holds the owners, deques and linked lists, `keyed.template` dictionaries and sets,
`given.template` the functions and the ways to make a container, and `helpers.template` the
library's functions on containers. The cases of `whole.template` are whole programs. The model
agrees with 523 of the 536 probes.
`behind.json` lists the probes on which the model is behind.
