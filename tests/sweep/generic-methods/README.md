# Feature: generic methods

A part of the feature of [the members of a
trait](../associated-types/README.md) (#2057): a method with parameters in
brackets, `def m[U: Writable](self, u: U)`, in a struct and as a requirement
of a trait. How parameters are bound is the rule of
[comptime-params](../comptime-params/README.md), and how a generic body is
checked that of [traits](../traits/README.md).

## Rule

1. **In a struct** a method with parameters is a generic function with one
   more argument. They are inferred or given, by position or name, for a
   method, a static method, an operator, a subscript, a call `a(x)` and an
   initializer alike (`gm_struct_*`, `gm_static_*`, `gm_op`, `gm_getitem`,
   `gm_call`, `gm_init*`, `gm_infer_*`, `gm_mut_self`, `gm_recursive`), with
   the same errors (`gm_unmet_*`, `gm_too_many_params`, `gm_infer_none_bad`).
   An initializer with parameters is one overload among the others: it may
   stand first or last, be the only one, and call another by `Self(...)`, and
   a call takes one without parameters where that fits (`gi_*`).
2. **As a requirement** it asks for a method with *the same parameters in
   brackets*, beside all that a plain requirement asks for. So
   - there are as many, in the same order, and types stand for types and
     values for values of the same type (`gm_more_params`,
     `gm_two_params_swapped`, `gm_value*`). A method without them does not
     meet it, nor does a generic method meet a plain requirement, though a
     call would fit (`gm_req_nongeneric`, `gm_impl_generic*`);
   - their bounds are the same *set of traits*, with what the traits inherit:
     the order, a name for the combination and a trait that another implies
     do not matter, but a weaker bound does not fit, nor a stronger one
     (`gm_req_order`, `gm_bound_*`, `gm_req_weaker`, `gm_req_stronger`);
   - their names do not matter, nor do defaults, `*` and `//`
     (`gm_req_name`, `gm_kwonly*`, `gm_infer_only`, `gm_value_default*`),
     and `u: Some[Writable]` is the same as `[U: Writable]` with `u: U`
     (`gm_some*`, `gm_named_vs_some`, `sm_*`);
   - types that use a parameter are compared by its position, with the normal
     forms of values (`gm_dep_*`, `gm_result_other`);
   - a method with a `where` does not meet it (`gm_where`).
3. **Through a bound**, `x.m(3)` is checked against the trait's declaration,
   with its names and its defaults, for parameters in brackets as for arguments
   (`gm_default_values`, `gm_bound_unmet*`, `gm_kwonly`): a default that only
   the struct has does not count there, and one that both have is the trait's
   (`bd_*`). It runs the struct's method for the types
   and values of the call (`gm_dispatch_two`, `gm_overload`,
   `gm_generic_struct`, `gm_static`, `gm_two_fit`).
4. **A default may be generic**, and may use the members of the trait
   (`gm_default_body*`, `gm_assoc*`, `gm_struct_param_in_sig`). Its body is
   checked once (`gm_body_err_generic`).
5. **A parameter that only a function's result tells** is inferred, for a
   function as for a method: `mp(sq)` gives `U` for
   `def mp[U: Copyable & Deinitable, F: def(Int) -> U](f: F)` (`fr_*`).

6. **On a field or an entry.** The receiver of a call may be a field, also the `value` or `key` of an entry
   of `d.items()`: `e.value(x)` calls the method `__call__` of the value, with its parameters inferred or given, as
   `f(x)` does for a variable (`gc_*`).

## Probes

`gl_or_list`: a method for `T` beside one for `List[T]` (#2501).
`gm_*`: each name says what differs from
`def m[U: Copyable & Deinitable](self, u: U) -> U`. `gi_*`: initializers.
`bd_*`: default values of parameters in brackets, in the trait and in the struct.
`sm_*`: `Some[...]` in a method of a trait.
`gc_*`: calls on fields and entries.
`fr_*`: a function type that names a parameter.
`rp_*`: longer programs that use traits, their members and generic methods
together.
