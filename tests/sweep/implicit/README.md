# Feature: implicit conversions

A part of the feature of conditional expressions (#1753)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
because the two arms of a conditional may differ by one conversion: what
the decorator `@implicit` on an `__init__` allows, and when the conversion
runs. [ternary](../ternary/README.md) holds the rule of conditionals. The
order in which a call evaluates its arguments is that of
[operand-order](../operand-order/README.md) (#1582), and a value's death
that of [destruction](../destruction/README.md) (#1592).

## Rule

The first hypothesis was that an implicit conversion is the call of
`__init__` written out where the value stands. The probes kept it for the
choice of the initializer and for lists, but not for the arguments of a
call: they are all evaluated before the first of them is converted
(rule 5).

1. **Declaration.** `@implicit` marks an `__init__` that accepts one
   positional argument. More parameters are allowed when they have
   defaults (`two_params`), and the initializer may raise: the conversion
   then raises where it is used (`rais`, `rais_noh`). `@implicit()` and the
   decorator written twice mean the same as one (`paren`, `twice`), and
   `@implicit(deprecated=True)` only adds a warning (`dep`).
   `@fieldwise_init("implicit")` marks the initializer that it makes, and
   `@fieldwise_init` alone does not (`fw_impl`, `fw_impl2`). On a method, a
   function, or the initializer that copies or moves, the decorator is an
   error (`meth_impl`, `def_impl`, `copyimpl`, `moveimpl`), as it is on an
   `__init__` that takes no positional argument or needs two (`no_params`,
   `two_req`).

2. **Where.** A value is converted where a value of a struct type is
   expected and the value has another type: a variable with a type, an
   assignment to a variable, a field or an element, a `return`, a result
   named with `out`, a default value, an element of a list, an array or a
   tuple with a type, `append`, an argument of a function, a method, a
   function value or an initializer, and an operand or a subscript that a
   struct's method takes (`var_*`, `asg_*`, `ret*`, `deflt`, `lst_*`,
   `arr`, `tup_c`, `append_t`, `arg_*`, `fnval_call`, `fw_arg`, `binop_*`,
   `idx*`). An operand on the left is converted only by a comparison, whose
   reflected method takes it as an argument (`binop_eq_l`, `binop_l`). The
   receiver of a method never is (`meth_recv`), and nothing is expected of
   the argument of a generic function (`trait_arg`). In `k[i] = v` the value
   must first fit what the getter gives, and is then converted for the
   setter: with a getter that gives an `Int` and a setter that takes a `C`,
   `k[3] = 4` converts twice and `k[C(3)] = C(4)` is `typeMismatch`
   (`idx_set`, `ord_set`, `set_expl`). When the getter gives the struct,
   that first conversion is the only one of the value, and it comes before
   that of the index (`set_same`).

3. **Which.** The parameter's type must be the type of the value. No
   second conversion helps:
   - a literal has its default type: `1` is an `Int` and converts through
     neither a `Float64` nor an `Int8` (`flt`, `i8lit`), `1.5` is a
     `Float64`, and `"a"` is a `String` (`flt2`, `strl`). A `Bool` and an
     `Int8` are not an `Int` (`boolc`, `i8`);
   - two conversions of a program are never chained (`chain`, `chain_d`),
     and neither are one and that into an `Optional` (`opt_c`, `opt_n`,
     `optinit`), while an `Optional` that is already one converts
     (`optinit2`);
   - an initializer called by name converts its own argument by the same
     rule, so `S2(1)` makes one conversion (`expl_chain`, `ov_init`).

   A struct without a marked initializer for the type is `typeMismatch`
   (`arg_noimpl`, `var_noimpl`). When several take the type, one is chosen
   ([implicit-overloads](../implicit-overloads/README.md)).

4. **Overloads.** A candidate that needs no conversion wins (`ov_exact`,
   `ov_method`). Between two that need one in the same argument, the call
   is ambiguous, whatever the types are (`ov_amb`, `ov_lit8`, `ov_flt`).
   Two exceptions: a string literal prefers `String` to a struct
   (`ov_str`), and an `Int` prefers a struct to an `Optional` (`ov_opt`).
   With several arguments, fewer conversions win (`ov_two`, `ov_mix`).

5. **When.** All the arguments of a call are evaluated first, in the order
   of the text. Then, parameter by parameter, each is converted or copied
   into what the parameter needs (`two_calls`, `ord_*`, `meth_order`):
   `r2(e(1), e(2))` prints `e 1`, `e 2` and only then `conv 1`. A
   variable is read when it is converted, so a later argument that changes
   it is seen (`ord_mid_bump`, `ord_o`, `ord_c`). A nested call finishes
   its own conversions before the outer one starts (`ord_nested*`), and
   the two operands of an operator are the arguments of its method
   (`ord_plus`). An element of a list, an array or a tuple is converted as
   soon as it is evaluated (`ord_list*`, `ord_tuple`), but for a list that is
   an argument itself ([argument-order](../argument-order/README.md), which
   also says when lists and tuples are built). So is each operand
   of `and` and `or`, whose calls are separate (`and`).

6. **What is passed.** The conversion makes a new value.
   - A parameter that borrows or owns takes it (`arg_lit`, `arg_var_lit`).
     A `mut` parameter is `immutablePlace` for a literal and `typeMismatch` for
     a variable (`arg_mut_lit`, `arg_mut_var`).
   - A `ref` parameter takes one made from a number that is not a place
     (`arg_ref_lit`, `ref_call`), and nothing made from a variable, an
     element or a struct value (`arg_ref_var`, `ref_elem`, `ref_d_call`,
     `ref_d_var`).
   - A `ref` variable with a type takes any value that converts to that type, and keeps
     what the conversion makes (`refbind`, `vref`, `vref2`, `ra_1`, `rb_12`), like a value
     of the type itself (`ra_9`, `ra_11`). It takes nothing that lies in no memory: a
     value of `Int`, `Float64` or another type that is kept in registers is
     `escapingReference` (`ra_3`, `ra_5`, `rb_1`), and so is `None`, written, given by a call or
     by a conditional (`rb_17`, `rf_*`), while an `Optional`, a `String`, a list and
     a tuple literal are fine, with a type written or not (`ra_6`, `ra_14`, `rb_2`,
     `rb_5`). A tuple that a function returns is not (`rb_13`). A value that does not
     convert is `typeMismatch` (`ra_4`, `ra_13`, `rb_19`).
   - The value that is converted is passed to the initializer like any
     argument: borrowed, or for `var` moved at its last use and copied
     before it (`arg_own_*`, `own_*`). A `^` on a value that is only
     borrowed changes nothing (`arg_xfer_d`, `var_dx`).

7. **Deaths.** The value that was converted dies at its last use, which can
   be the conversion itself: `convd 4`, `ddel 4`, then the body of the
   function (`arg_last_d`, `arg_call_d`). After the call the values that
   conversions made die, the last made first, then those that the
   arguments made themselves (`ord_deaths`, `ord_deaths2`).

8. **Errors.** The misplaced decorators of rule 1 have no error class yet. A
   value that no initializer takes is `typeMismatch` where a type is
   expected, and `noMatchingInit` in a call of the initializer by name
   (`expl_*`), even of a `C` that is a value, as in `C(C(1))` (`cc`). All the
   initializers of a struct are checked before a member that follows the first
   of them (`init_order`), as the overloads of a function are.

## Tested by prediction

A generator wrote 140 random functions of two to four parameters: borrowed
and `var` parameters of structs that convert, borrowed and `var`
parameters of the struct they convert from, and `Int`s, given literals,
calls, variables used again or not, and values made in place. Rules 5 to 7
predicted every line that the 140 printed, and the first 40 were enough to
state them. Twenty of the functions are recorded, as `r_4` and `r_7`. The
rules on declarations, types, overloads and errors rest on the probes
written by hand.

## Probes

`calls.template` holds the structs `D`, a value to convert, `C`, which
converts from `Int` and `D`, `O`, which takes its `D` with `var`, and the
functions that take them. `types.template` holds structs that convert from
other types and the operators. `C`, `D` and `O` print each conversion, copy,
move and death. The names say what is probed: `arg_`, `var_`, `asg_`, `ret`,
`lst_`, `idx` and `binop_` the places of rule 2, `expl_` an initializer
called by name, `ov_` overloads, `ord_` the order, `own_` a value taken with
`var`. The files of one program declare something that the others must not,
such as a misplaced decorator. `bindings.template` is for `ref` variables, `ra_*` and
`rb_*`.

## The model

The model follows this rule on every probe but those of `behind.json` (#2501). In `ln_implicit_init`
an argument that is a vector converts to `Box[n]`, and the model finds no `n`.
