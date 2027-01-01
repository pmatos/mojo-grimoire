# Feature: the choice between overloads

A part of the feature of variadic parameters
([variadics](../variadics/README.md), #1917)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). A
function with `*args` is seldom overloaded without a question about which one
a call takes, so this folder looks for the general rule. It contains the
costs that [iterators](../iterators/README.md) (#1825) found for `var` and
read parameters, and adds generic, `ref`, variadic and defaulted ones.

## Rule

This rule explains the recorded result of every probe in this folder. Of the
candidates that can take the call, compare these in order. The first that
differs decides, the lower one wins, and candidates equal in all of them make
the call `ambiguousCall`.

1. The number of implicit conversions, where that of a literal counts once and
   that of any other value twice ([overload-costs](../overload-costs/README.md),
   [overload-conversions](../overload-conversions/README.md)).
   A candidate whose `*xs` and `**k` all stay empty has one more for each of them,
   as much as the conversion of a literal (`hv_*`).
2. A candidate none of whose `*xs` and `**k` receives an argument comes before one
   where one of them does.
3. The sum of the costs of the arguments, by the table.
4. A candidate without a `*xs` comes before one with it. A `**k` does not count here.
5. The number of parameters in brackets, with or without a default value. A
   variadic one, `*Ts` or `*ns`, counts as two, and so does each `ref` parameter.
   A view with an open origin counts too
   ([text-overloads](../text-overloads/README.md)).

A function that cannot raise also fits a bound or a parameter in brackets whose
function type says `raises`. How that ranks beside one whose type does not say it
(`ra_*`):

- Given to a bound, `F: def() raises -> None` with `f: F`, a function or a closure
  counts one more conversion in part 1, as that of a literal. A literal that converts
  elsewhere in the call then ties (`ra_c_against`), and two outweigh it (`ra_c_fn_against2`).
- As a value in brackets, `f: def() raises thin -> None`, it counts nothing in part 1
  (`ra_v_against`).
- Between candidates equal in part 1, the one whose type does not say `raises` wins, also
  over one with fewer parameters in brackets or without a default value (`ra_c_more`, `ra_v_more`).

A number in brackets that converts, `run[3]` for `k: Float64`, counts nothing, so
`k: Int` and `k: Float64` make `run[3]()` ambiguous (`ra_v_conv`, `ra_v_conv3`).

| Argument | read | `var` | generic | `ref` | `*xs` |
| --- | --- | --- | --- | --- | --- |
| a place of a struct type or `String` | 0 | 2 | 0 | 0 | 0 |
| an owned value of such a type | 1 | 0 | 1 | 1 | 1 |
| a place of type `Int` | 0 | 3 | 1 | 1 | 1 |
| the `Int` that a call returns | 0 | 0 | 1 | 1 | 1 |
| a literal of a number | 0 | 1 | 1 | 1 | 1 |
| another constant, such as `True` or `Int(3)` | 0 | 3 | 1 | 1 | 1 |

A generic, variadic or pack parameter that is `var` costs what `var` costs. A
default that the call uses costs what a variable passed there would, so
`var p: T = T(5)` costs 2 and `var n: Int = 5` costs 3, while a read one costs
nothing (`gen_de_*`). A type parameter whose bound gives `TrivialRegisterPassable`
costs what a read parameter costs, not a generic one (`gen_r1_*`). An argument for `var **k: X`
costs what one for `var *xs: X` does, and `**d^` costs nothing.

So `f(1)` prefers `f(a: Int)` to `f(*a: Int)`, to a generic one and to one
that converts, and `f(a)` beside `f(a, b=1)` is ambiguous
([defaults](../defaults/README.md)).

### Which candidates can take the call

- A generic candidate can when the brackets, the arguments and its default values
  give each parameter in brackets a value that meets its bound and its `where`
  (`gen_ex_*`, `gen_no_fit_*`, `gen_wh_*`). It then counts with the types that
  these values give its parameters.
- Nothing but part 5 prefers one generic candidate to another. A stricter bound
  (`gen_bd_*`), or `List[T]` or `Box[T]` instead of `T` (`gen_ns_*`, `gen_bx_*`,
  `gen_ar_*`), makes no difference, so such a pair is ambiguous.
- When none can, the error is `noMatchingInit` for a function and
  `noMatchingMethod` for a method, whatever does not fit: the brackets, the number
  of arguments, a keyword or a type. An error inside an argument comes first
  (`gen_er_*`).

### Initializers

- An initializer with parameters in brackets competes with the others of its struct,
  and with the one that `@fieldwise_init` gives, by the rule above (`in_o_*`, `co_*`).
- Whatever makes a call unfit, the error is `noMatchingInit`: a bound, a claim, the number of
  arguments, a keyword or a parameter that nothing tells (`in_s_*`, `in_err_where`).
  `S.__init__[Int](3)` gives values in brackets (`in_s_explicit`).
- One that repeats the types of the fields is `duplicate` beside `@fieldwise_init`,
  whatever stands in its brackets, and also when its parameters are keyword-only (`in_f*`).
- The initializer that `Defaultable` gives a struct takes `S()` before a generic one
  whose parameters all have default values (`in_trait_def`), and ties with one without
  brackets whose parameters all have them (`in_d3`).

### In a generic body

A body with type parameters is checked once, so a call in it chooses once for all
types. `f(x)` with `x: T` takes the generic candidate even where `T` is `Int`,
and a call from outside with an `Int` takes the other one (`gen_b_*`, `gen_mb_*`).

Two declarations of a struct whose parameters have the types `Int` and `E`, a parameter of the struct in
brackets, stay two when `E` is `Int`. A call from outside, `Q(1).f(2)`, takes the one with `Int`, and one
in a body where the argument has the type `E` takes the other (`gen_iq_*`, `eo_*`, `ep_*`). `X(3)` for a
type parameter `X` names the initializer that a trait asks for ([defaults](../defaults/README.md)).
A method of an instance and a static one of the same name compete by the same rule (`en_*`).

### Redefinition

Two declarations of one name are the same one when their parameters in brackets
have the same kinds and the same types or bounds, in order, and the other
parameters have the same types when those in brackets are told apart by their place
only. Names and default values do not count. Another bound, number, order of use or
`where` makes an overload (`gen_re_*`, `gen_bd_same_nocall`).

## How it was tested

The table was fitted on hand-written programs and on every pair of kinds for
an `Int` or `String` argument (300 choices, `int_*`), then used to predict:

- every pair of 43 signatures of up to three fixed parameters, plain and
  generic, with and without a `*` parameter, called with one to three
  arguments: all 1,018 as predicted (`pair_*`), once a pack was counted as
  two;
- two rounds of 300 random sets of two or three candidates with `var`, read,
  generic, defaulted and variadic parameters: 299 of 300 in each (`rand_*`).
  The two misses had a `var` parameter whose default was used, and gave the
  last sentence below the table.

Another 970 programs checked the generic part: pairs of declarations with type and
value parameters, functions and methods, called with places, owned values, literals
and brackets. They gave the count of a `ref` parameter, the cost of a default value
and the sections after the table.

For initializers, 1,080 programs were compared with the model: 480 sets of initializers
that differ in one kind of parameter, which gave the row for a constant `Bool`, and 600
random structs. All but those that need what the status lists agree.

For `**k`, 447 pairs of signatures with `*xs`, `**k`, default values and keyword-only
parameters (`kv_*`) gave parts 1, 2 and 4, and 1,071 random sets of two or three
candidates tested them (`kq_*`, `kr_*`): all as predicted. Before that, the rule had
the three cases of a `*xs` (none, filled, empty) as one part, which agrees with it as
long as there is no `**k`.

A sample of each is recorded here, the generic ones as `gen_*`, those for initializers as
`in_*` and `co_*`. `kinds_*` are pairs of kinds of
parameters for `Int` arguments, and `ov_*` the hand-written ones.

## Conversions by an initializer with brackets

`@implicit def __init__[A: Writable](out self, x: A)` converts a value of any type
that has the traits (`in_i_*`, and `ic_*` in `open_conversions_*`):

1. An `@implicit` initializer without brackets that takes exactly the type of the value comes
   first, whatever the order in the file. An `Int8` goes to the one with brackets, not to an
   initializer that takes a `Float64` (`ic_ir1`, `ic_ir8`).
2. Otherwise the value converts by the one initializer with brackets that the call `S(x)` could
   run: default values in brackets and the `where` clause count (`ic_ip14`, `ic_iw3`), and
   `Tuple[A, C]` or `Optional[A]` takes a value of that form alone (`ic_ip8`). When two take
   it, nothing converts it: `typeMismatch` even where a call would prefer one (`ic_ir3`).
3. It costs what any other conversion costs, so beside a parameter of the type `Float64` the
   literal `1` is ambiguous (`ic_ka2`), and beside `Int` it is an `Int` (`ic_ka0`).
4. `None` does not convert when the bounds name `Writable` (`ic_kn2`), although `print` writes
   it. In any call the value `None` lacks `Writable`, `Defaultable`, `Equatable` and `Hashable`
   (`ic_n1`, `ic_n7`, `ic_m3`, `ic_m4`, `ic_m6`), so `f(None)` runs for `[A: Copyable]` alone
   (`ic_km0`). `NoneType` in brackets has the first two: `f[NoneType](None)` runs (`ic_n2`, `ic_m12`).
5. A list literal never converts. When one initializer would take it, as a list, an array or, with one
   element, a number, the error is `noMatchingInit`, and `typeMismatch` otherwise
   (`ic_ik4`, `ic_ir5`, `ic_jp10`). That holds without brackets too. `{1}` is `S(1)` (`ic_ik10`).

6. The bound may be a function type, `[F: def() -> Int](out self, f: F)`. The name of one function that
   fits converts, and so does a closure, whatever it captures, as an argument, in a declaration, an
   assignment, a `return`, a list and an arm of a conditional expression (`fc_im*`, `fc_la*`). A variable that
   holds a function, the name of several functions, and a function or a closure of another type are
   `typeMismatch` (`fc_imp4`, `fc_imf1` to `fc_imf3`, `fc_la10`). So is a `lambda` as an argument
   (`fc_la1`), but elsewhere it converts (`fc_la3`, `fc_la24`).

## An error inside an argument

When no parameter in brackets gets a value, or the number of arguments is wrong, the first argument with
an error of its own is the error: `f(zz)`, `s.m(1, zz)` and `f(x=zz)` are `unknownVariable` for an unknown `zz`,
and `f(1 + "a")` is the error of the operator (`ae_*`). `[]`, `{}` and the name of a function have no error of
their own.

## The initializer that `Defaultable` gives

In a struct with the trait, `S()` runs the initializer that the trait gives beside ones with
brackets, whatever default values these have (`in_d4`, `in_d5`, `in_trait_def`, `ic_f9`). Beside
one without brackets whose parameters all have default values it is `ambiguousCall` (`ic_f1`,
`ic_f2`, `ic_f8`).

## The empty `*xs` may be a compiler bug

The language reference says the opposite of the second sentence of part 1: "A
candidate that passes no values to a `*args` argument wins"
([overloads](https://mojolang.org/docs/reference/function-overloads/)). By
that sentence `f(1)` takes `f(a: Int, *b: Int)` before `f(*a: Int)`, and the
compiler takes the second (`ov_two_var`, `ov_two_var_b`, some of `pair_*`).
That sentence holds in all the probes with no exception, so it is stated here as
the compiler has it. Draft:
`docs/conformance/compiler-bugs/issue-1917-empty-variadic.json`. If Modular
calls it a bug, these probes change with the pin.

## Status

Steps 1 to 5 of #1917 are done: the model follows the rule for functions, methods and initializers, and agrees
with every probe of this folder but `vo_list_beside_inits` (#2501): a method for `List[T]` beside ones for a `String` and an `Int`,
where the struct also has an initializer with `*xs` and one with only keywords.
