# Static methods called through a value

Probes of `x.f(…)` where `f` is declared after `@staticmethod` (#1819), and of
static and ordinary methods that share a name. `S.f(…)` and `Self.f(…)` are in
[small-forms](../small-forms/README.md#decorators). The programs of
`value_*.cases.json` share a struct `T` that prints when it is made, copied, moved
and destroyed, and functions that print when they are called.

## The rule

`x.f(a)` runs what finding `x` runs, and then `S.f(a)`, where `S` is the type of
`x`. The arguments, the result and every error are those of `S.f(a)`.

1. **The value is not used.** A variable, or a field of one, may be uninitialized
   (`p_uninit_later`, `p_field_uninit`) or moved away (`p_moved`), and the call
   does not keep it alive (`p_last`). `x^.f(a)` moves nothing (`p_transfer_later`).
   It may be passed as a `mut` or `var` argument of the same call
   (`p_arg_mut`, `p_arg_own`).
2. **What finds it runs first**, before the arguments (`q_o_arg_before`): the index
   and its check (`p_elem`, `p_elem_range`), a getter (`p_getter`,
   `p_ref_getter`), a call or a construction (`p_temp_call`, `p_temp`). A value
   made that way is destroyed at once, before the arguments run
   (`p_two_temps`).
3. **A conditional** `(a if c else b).f(e)` runs `c`. When both arms are variables
   or fields of variables, neither is looked at (`p_ternary`, `s_t_uninit`).
   Otherwise the chosen arm runs too. A place is then read, without a copy, and must have a
   value (`s_t_uninit_mix`). A value is made and moved once more
   (`p_ternary_temp`). A transfer beside a place counts as a place, and one of two
   transfers moves once (`s_t_move`).
4. **Only a call.** `var g = x.f` is an error, as it is for an ordinary method
   (`p_fn_value`, `q_v_attr_noncall`), and another one when the struct declares
   several methods of the name (`b_two`).
5. **Statements around it.** What finds the receiver stands in the turn of the
   call among the operands, the assignments and the conditions around it
   (`q_w_*`, `s_a_*`), also where the target of an assignment has an index
   (`s_a_assign_elem`, `x_as_*`).

### Static and ordinary methods of one name

Both may exist when their signatures differ. A static `f(self: S)` and an
ordinary `f(self)` are a redefinition (`q_w7_dup`, `x_dup_*`). A call chooses
among all of them, by the usual measures in the usual order:

1. the fewest implicit conversions (`q_w3_conv`, `r_conv_*`);
2. the fewest mismatches of conventions, where the receiver counts for an
   ordinary method, as it does without static ones: one for a temporary that `self`
   borrows, two for a variable that `var self` copies (`r_var_self`);
3. the fewest parameters, where a static method counts one for the receiver
   (`r_ref_self`);
4. at a tie, the ordinary method.

So with a static `f()` and an ordinary `f(self)`, `x.f()` runs the ordinary one
(`q_w_sm_var`) and `S(1).f()` the static one (`q_w_sm_temp`). Through the struct,
`S.f(x)` chooses among them with `x` as an argument (`r_type_*`). A trait can require a
static and an ordinary method of one name, and each is met by one of its kind
(`r_trait_mixed`). Where `X` has a trait of each kind, `x.f()` runs the ordinary one and
`X.f()` the static one (`r_trait_both`).

### Overloads that may raise

A declaration with `raises` counts one mismatch more than one without, for
functions and methods alike, in a function that may raise and in one that may
not (`y_*`, `r_raises*`). So of two that fit equally well the one that cannot raise runs (`r_raises_static`).
A raising one still runs when it saves a conversion, though the call is then an error
where nothing may raise (`y_c_conv`, `y_n_conv`), ties with one that has one other
mismatch (`y_c_mismatch`), and loses to one that only binds more parameters
(`y_c_bind`).

## Probes

The first letter is the round of the search: `p_*` receivers, `q_*` operand order
and the first overloads, `r_*` overloads, `s_a_*` statements around the call, `s_t_*`
conditional receivers, `v_*` conditional receivers nested in others, `x_*` uses, assignment
order and generic code, `y_*` overloads that raise, and `b_*` methods, static or not, named
without a call.

## Status

The model follows these rules. `behind.json` lists what it leaves out. Of a method
named without a call that is the class of the error where it is assigned to, printed,
subscripted or converted, where a later error comes first, and for `x.__init__`
(`b_*`). The rest is not about static methods: `Dict` literals that move their values once more (#1770),
`*args` (#1917), overloads of a generic and a plain function (#1917), a transfer out of a
call's value (#1599), and an index into a list literal (#1891).

`var b: B; b.b = T(3)`, with a destructor on `B`, is not recorded, for the compiler
destroys the field that was never made, and the model rejects it (D-0003).
