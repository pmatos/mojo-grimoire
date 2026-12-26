# What a converted argument costs in the choice between overloads

A part of the choice between overloads (#1917), whose rule and table are in
[variadic-overloads](../variadic-overloads/README.md). These probes measure
the costs of an argument that is converted, and of views, which that table leaves
out (#1819).

## The rule

A call compares first what the implicit conversions weigh, then the sum of the costs
of the arguments. These are the weights:

| Argument | Its conversion weighs |
| --- | --- |
| anything but the literals below: `k`, `True`, `Int(3)`, `T(8)` | 2 |
| a literal of a number or a text, and operators on such (`3`, `2 + 2`, `1.5`, `"a"`), to another type than `Int`, `Float64` or `String` | 1 more than to that one |
| such a literal to `Int`, `Float64` or `String` | less than 1, more than nothing |
| `None` to an `Optional` | less than 1, more than nothing |

So on `(k, 3)` the candidate `(a: Int, b: U)` beats `(a: U, b: Int)`, on
`(k, 3, 3)` the candidates `(a: Int, b: U, c: U)` and `(a: U, b: Int, c: Int)` tie, and
with one more `3` the second one wins. The third row counts only beside a parameter of
the literal's own type, such as `StringLiteral`: every other type is a step away.

An argument that an implicit conversion changes is
passed as the temporary that the conversion makes:

| Parameter | Cost |
| --- | --- |
| read | 0 |
| `var` | 1 when its type is register-passable, else 0 |
| `ref` | as `var`, and only for an argument outside memory |
| `mut` | cannot be passed |

An argument outside memory is a literal, `None`, or a register-passable value that
is not a place, such as `k + 1`. A place, and a value of a type kept in memory such as
`T(3)`, converts for a read or `var` parameter but not for a `ref` one, also when
the call has a single candidate.

A conversion to an `Optional` that holds a register-passable type, such as
`Optional[Int]`, costs one more in every row. Otherwise it makes no difference which conversion it is: a literal of a number or of a text, a
`Bool` to a boolean scalar, an `@implicit` initializer, or a value or `None` to an
`Optional`, and a list or an array to a view.

Not converted:

- a constant of a register-passable type costs 0 for read and 1 for `ref`. For `var` a
  literal of a number, or arithmetic on such, costs 1, and any other constant 3, as a
  place does: `True`, `1 < 2`, `Int(3)` (`const_*`);
- a view costs what other register-passable values do: 3 for `var` and 1 for `ref` and
  `mut` when it is a place; and a slice costs what the value of a call does.

A declaration with `raises` costs one more
([static-methods](../static-methods/README.md#overloads-that-may-raise)),
if its result is returned in registers
([implicit-overloads](../implicit-overloads/README.md)).

## Two initializers that convert the same value

When two `@implicit` initializers of the struct take the value equally well, the conversion is
`ambiguousCall` where the value goes to a variable, a result or `S(x)`, and `typeMismatch` for an
argument (`tb_*`, `te_a*`, `te_f*`). Fewer parameters in brackets win (`te_b*`, `te_c*`), and none win over some
(`te_d*`). A list literal converts by no initializer: `noMatchingInit` when exactly one would take
it, and for an argument `typeMismatch` when two or none would (`td_*`).

A literal also converts by an `@implicit` initializer that takes the type of its literals, `s: StringLiteral`
or `n: IntLiteral`, wherever another value would convert (`lt_*`). It is preferred to one that takes the
`String` or the `Int`, in any order of the declarations. A variable, a literal of another kind and
`"a" if c else "b"` do not convert by it. `3 + 4` is a literal.

A `for` over a call that is ambiguous has that error before any of its own (`tb_y19` to `tb_y25`).

## Probes

`TYPE_CONV_K` calls `f(CONV a: X)`, which prints 1, beside `f(a: X)`, which prints 2
and has other parameters that cost `K` more. So the smallest `K` at which the first
one runs, or at which the call is ambiguous, gives the cost. `TYPE_CONV` has the
first one alone. `weight_*` (`ARG_TYPE_N`) call `f(a: X, ..)`, which converts the first argument,
beside one that converts `N` literals `3` to a struct instead. The names of `TYPE` that start with `u_` and `v_` convert to a struct in memory
and to a register-passable one, `some*` and `none` to an `Optional`.

## Status

The model follows the rule; 600 random sets of two to four candidates with one to three
arguments gave the same choice as the compiler. A `ref` parameter that is a view
competes for a list literal, and the call has no matching function when it wins
(`viewlit_ref_2`). It agrees with every probe here but `tb_y24`, which waits for #1329.
