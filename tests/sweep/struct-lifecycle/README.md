# Feature: unmovable types, `deinit` parameters, registers

A feature of the rule loop (#2051)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
the forms of a struct's life beside
[explicit destruction](../explicit-destruction/README.md), whose rule these
probes share. They cover structs that opt out of `Movable`, parameters that
take `deinit`, calls of `__deinit__` by name, and structs passed in
registers.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **`not Movable`.** A value of such a type stays where it was made. A
   call that makes it writes it where it belongs: a variable, a result, an
   `out` parameter or a field (`m_basic`, `m_return_direct`, `m_out`,
   `m_field_init`), and a new value may replace it (`m_assign`). To store
   `x^` in a new place is `notMovable`: a variable, a field, a result, or
   the choice of a conditional expression (`m_move`, `m_field_init_param`,
   `m_return_local`, `m_ternary`). A call may take `x^` where it stands: an
   argument of a `var` parameter, a receiver, or what `_ =` discards
   (`m_var_param_move`, `m_deinit_self`, `m_var_self`, `m_underscore`). Its
   own move initializer changes nothing (`m_own_move`).
   A list, an array, an `Optional` or a tuple cannot be made from such
   values, `noMatchingInit` (`m_list`, `m_array`, `m_opt`, `m_tuple`),
   though an empty list can (`m_list_type`). A struct with such a field and
   `@fieldwise_init` is `recursiveStruct` (`m_field`, `m_field_not`).
   `Copyable` and both register traits need `Movable` (`m_copyable`,
   `m_rp`, `m_trp`: `traitConformance`). Such a type fits the bound `AnyType` and not `Movable`
   (`m_generic_any`, `m_generic`).

2. **`deinit` parameters.** A method takes `deinit` for `self` and for any
   other parameter of the type `Self`, and a static method too
   (`n_deinit_other`, `n_deinit_both`, `n_deinit_static`). Of another type
   it is `invalidSelf`, in a function `invalidConvention`
   (`n_deinit_foreign`, `n_deinit_free`). Such a parameter dies field by
   field, and its destructor does not run (`n_deinit_notself_field`). It is
   passed as a `var` parameter is, so `^` is needed (`n_deinit_other_plain`).
   It may be changed and passed on (`n_deinit_param_mutate`,
   `n_deinit_recursive`), and `self^` moved to a variable is an ordinary
   value again (`n_deinit_self_abandoned_move`).

3. **`__deinit__` by name.** `x^.__deinit__()` and `T.__deinit__(x^)` run
   the destructor there (`g_deinit_name`, `g_deinit_method_T`,
   `g_deinit_method_synth`). A type that opts out has none to call unless
   it declares one (`p_deinit_method_L`, `p_deinit_name_L`:
   `unknownAttribute`). `deinit(x^)`, a function of the prelude,
   needs `Deinitable` (`g_deinit_fn`, `p_deinit_fn_L`: `typeMismatch`).
   `forget_deinit(x^)` ends a value and runs nothing (`g_forget`,
   `p_forget_field`).

4. **Registers.** A `RegisterPassable` struct lives as any other: it may
   declare a copy initializer and a destructor, may opt out of `Deinitable`
   and is borrowed and changed in place (`r_basic`, `r_own_copy`,
   `r_not_deinitable`, `r_mut`, `r_ref_bind`). It may not declare a move
   initializer, and each field must be passed in registers too
   (`r_own_move`, `r_string_field`, `r_struct_field`: `traitConformance`).
   A `TrivialRegisterPassable` struct may declare neither, nor opt out of
   `Deinitable` (`r_trivial_own_copy`, `r_trivial_own_move`,
   `r_trivial_not_deinitable`), but may have methods that take
   `deinit self` (`r_trivial_deinit`).

## Status

`behind.json` lists the probes on which the model is behind.
