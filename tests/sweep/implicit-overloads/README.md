# Feature: `@implicit` and the choice among initializers

Part of the choice between overloads
([variadic-overloads](../variadic-overloads/README.md), #1917) and of implicit
conversions ([implicit](../implicit/README.md), #1753): what `@implicit` changes
when a call or a conversion can run several initializers, which initializers may have it, and
what `raises` costs an overload.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **In a call, `@implicit` loses the last tie.** Of two initializers that are
   equal in everything that the choice compares, the parameters in brackets included, a call
   `Q(4)` runs the one without `@implicit`, whatever their order is (`im_pd_*`,
   `im_dd_*`, `im_ps_*`). If both have it, or neither, the call is
   `ambiguousCall`. Anything else that the choice compares decides first: a
   `*xs` that takes the argument, a `ref` parameter or a parameter in brackets makes an
   initializer lose also when the other one is `@implicit` (`im_pv_*`, `in_ref_*`,
   `in_gen_*`).
2. **A conversion chooses as a call does, among the `@implicit` ones only.** They
   must take the type of the value itself. With `n: X` and `var k: X`, a
   variable runs the first. A new value or a transfer runs the second when `X` is kept in
   memory, and the first when it is an `Int`. The literal of a text ties
   (`ii_*_rv_*`, `ii_*_vr_*`). So the conversion of a variable and that of what a call
   gives may run different initializers.
3. **A tie among them** is `ambiguousCall` where a variable has a type, in a `return`
   and for an element of a list, and `typeMismatch` for an argument of a function, which is then
   not converted at all (`ii_*_rd_*`, `im_*_11_*`). A list literal is no value of
   the type that an initializer takes, so it is `noMatchingInit` for a variable or a result, and
   `typeMismatch` for an argument.
4. **Which initializers may have `@implicit`.** One argument given by position
   must be enough, and some parameter must take it. `*r: Int` and `**r` beside such a
   parameter need nothing (`iv_pack`, `iv_kw`), nor do parameters with a
   default value, and `*r: Int` can take the argument itself (`iv_packonly`). A keyword-only parameter without a default
   value, two parameters without one, no parameter at all, or only `**r` are an error of the
   declaration (`iv_reqkw`, `iv_onlykw`, `iv_two`, `iv_pack2`, `iv_none`, `iv_kwonly`).
5. **What `raises` costs.** A function that may raise costs one more
   ([overload-conversions](../overload-conversions/README.md)) only when its result is
   returned in registers. That holds for `Int`, `Float64`, `Bool`, `None`,
   `StaticString`, a function, a vector, a struct that is `RegisterPassable`, and an
   `Optional` or a `Tuple` of these. With a `String`, a list, an array, a
   dictionary or any other struct as the result, `raises` costs nothing, and the two
   functions tie (`ro_*`, `ra_*`). An initializer gives a struct in memory, so `raises` costs
   it nothing either (`in_raise_*`, `ra_i`).

## Probes

- `im_*` and `in_*`: two initializers that take the same argument. The number after the
  form says which of the two are `@implicit`, `10` for the first alone, and an
  `_r` at the end that they stand in the other order. The last part is the use: `call` for
  `Q(4)`, `ann` for a variable with a type, `arg` for an argument, `ret` for a
  result, `lst` for a list, `var` for `Q(x)` of a variable.
- `ii_*`: two `@implicit` ones that take the type of the second part. `rv` is a
  read and a `var` parameter, `vr` the same in the other order, `rd` two read ones, `fr` a read and a `ref` one.
- `iv_*`: which initializers may have `@implicit`.
- `ra_*`: `raises` on a function, a method, a static method and an initializer.
  `ro_*`: by the type of the result.

## Status

Steps 1 to 5 of the loop are done. [behind.json](behind.json) lists nine of the
409 probes under #1917: a list literal as an argument that two initializers
take (`ii_lst_rd_lit_arg`), a tie of two `@implicit` initializers with parameters in brackets
(`in_gen2_11_ann`), functions that go through the keys of a dictionary (`ro_dict`), and six
`@implicit` initializers that do not accept a single positional argument (`iv_*`), which the
model refuses as a syntax error and not as a wrong program.
