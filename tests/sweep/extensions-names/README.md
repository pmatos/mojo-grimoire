# Extensions: special functions, `self` and bare names

The second part of the feature of [extensions](../extensions/README.md)
(#2503).

## Rule

1. **A function of an extension is checked as a free function**, not as a
   method.
   - *Special functions that must be methods* are rejected, `notAMethod`,
     used or not: every unary, binary, reflected and comparison operator,
     `__bool__`, `__invert__`, `__contains__`, `__is__`, `__isnot__`, `__pow__`,
     `__rpow__`, `__mlir_i1__`, `__del__` and `__deinit__` (`nm_*`; `d_deinit_*`
     and `op_*` in `extensions`). An error of its signature or its number of
     operands comes first (`nm_method_only_arity`, `nm_method_only_vs_sig`).
     `Operators.methodOnlyOperator` of the model has this rule for free
     functions.
   - All others work: the in-place operators, with their checks of operands and
     result (`nm_iadd*`), `__await__`, `__call__`, `__getitem__`,
     `__setitem__`, `__getattr__`, `__len__`, `__iter__`, `__next__`,
     `__enter__`, `__abs__`, `__divmod__` and the like (`nm_free_b`,
     `im_free_a`, `im_iter`, `op_*`). A `for` loop still needs the struct to
     conform to `Iterable` (`nm_iter_loop`).
   - `with` calls the `__enter__` of an extension and skips its `__exit__`,
     with no error, so an error in the body is not handled either
     (`nm_with_exit*`, `wi_exit_err_only_ext`). An `__exit__` in the struct is
     called (`nm_with_exit_struct`), and one in both is ambiguous
     (`wi_enter_struct_exit_both`).
   - `__init__` is as in a struct (`rc_init_*`), and may also be a static
     method that returns the value (`sc_static_out`).
2. **`self` is not required.** A function without `@staticmethod` whose first
   parameter is missing, or has another type than `Self`, is no error. It is
   called on the type, `P.f()`, and on a value only when the first parameter
   takes it (`rc_no_self_*`, `rc_wrong_self_*`, `rc_typed_*`). Both are errors
   in a struct (`rc_no_self_struct`, `rc_wrong_self_struct`). A first parameter
   without a type is `Self`, whatever its name, and any other needs its type
   (`rc_untyped_first_other_name`, `sc_untyped_second`). `out self` without a
   type is a `None` result, except in `__init__` (`rc_out_self*`).
3. **A bare name in the body** is looked up in this order:
   - the locals and parameters of the function, bindings of `for`, `with` and
     `except` among them (`b2_*_name`), which may take any name below,
     where a struct reports a second declaration of its parameter's name
     (`sc_local_shadows`, `sc_param_shadows`, `bp_*`);
   - the members of *this* extension and the parameters of the struct
     (`sc_const*`, `sc_static`, `sc_recursive_bare`, `bp_bare_*`). A method
     is found as a function that takes `self` first (`sc_method_with_self`);
   - the file, the star imports and the prelude.

   This holds in types, default values, lambdas and comprehensions too
   (`b2_type_in_*`, `b2_param_list`, `b2_lambda`): a member named `Int` hides
   the type in the signature of the next (`b2_member_named_int_in_sig`), and
   `K = 8` assigns to the constant `K`, an error (`b2_assign_bare_const`).

   So an own member hides a function of the file or `print`, and is not an
   overload of it (`sc_method_vs_file_fn`, `sc_hides_print`,
   `sc_overload_merge`). In a struct a bare name skips the members
   (`sc_struct_method_vs_file_fn`, `sc_hides_print_struct`).
   A method where a type is expected is `valueAsType`, as in a struct (`ma_*`).
   The members and fields of the struct and of its other extensions are
   unknown when bare (`bp_bare_field`, `bp_bare_const`,
   `sc_const_other_ext`). The bare name of an own static method of a generic
   struct has the struct's parameters unbound (`sc_generic_static`).
4. **Implicit uses** find the members of an extension: an `@implicit`
   initializer, a slice, an index that gives a reference (`im_*`). Those that
   go through a trait do not: `print`, a condition, `in` a list, an implicit
   copy (`im_eq_via_conform_struct`, `im_copy_no_trait_implicit`,
   `im_bool_ctx_struct_boolable`).

## Status

All probes are recorded and explained; see
[extensions](../extensions/README.md#status). The model disagrees on three (#2501). Two are
the same without an extension: `im_list_literal`, an initializer that
takes a list literal, and `im_eq_via_conform_struct`, the order of an unknown
bound and an error in `main`. In the third, `ma_int_own_result`, the method `Int` of an
extension has the result type `Int`: it is `recursiveStruct`, and the model gives `valueAsType`.
