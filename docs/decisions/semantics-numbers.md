# Current decisions: numbers

This page continues [semantics.md](semantics.md) with the number types: the
integers of each width and the scalar of `DType.bool` (#1331). The rule that
the compiler follows, with the probes it comes from, is in
[the integers feature](../../tests/sweep/integers/README.md) and
[the literal-types feature](../../tests/sweep/literal-types/README.md).
Floating-point types wait for #1028.

## One type for every number

`Ty.num` holds a `NumTy`, an integer kind or the boolean scalar, and `Int` is
the kind `int`: `Ty.int` is only a shorter spelling of it. So a rule stated
for a number holds for `Int` too, with no second copy: the lane `x[0]`, the
truth test, printing and the in-place operators. The interpreter keeps the
older value `Value.int` for an `Int` and `Value.num` for the others.

Rejected: a type `sized` beside `Int`. Every place that tests for `Int` would
have needed a second case, and a missed one accepts or rejects wrongly
without a build error.

## Where a literal takes its type

Inference gives a literal its type, and the checker never converts one. A
literal that takes a type becomes `Expr.num`, a number of that type with its
value wrapped, so the later stages see no literal beside a typed number. A
literal that stays an `Expr.int` is an `Int` or an exact value still to be
converted. Inference folds operations on literals, so
`var x: Int8 = (1 << 70) >> 64` is 64. It leaves an operation unfolded when
the result is no integer, and running it stops outside the subset.

A comparison of two literals that both fit in `Int` is left as written, since
the checker treats it as a constant condition.

## What the running program does not settle

The human ruled on 2026-12-13 and 2026-12-20 that an operation whose result
differs between builds is outside the subset, and only when it is evaluated.
The outcome is `outside`, exit 3, as for
[a length above `Int.MAX`](semantics-interpreter.md#the-interpreter):

- a shift by a count below zero or at least the width;
- `/` with a zero divisor;
- the least value of a signed type divided by -1, where
  `IntDivision.settled` says that builds differ. On constants `//` and `%`
  give the wrapped result. The quotient of `Int128` and `Int256` read from
  a list differs between builds, while the one read from a parameter does
  not; the model gives the wrapped result for both.

A negative exponent is no such case. Every build stops with the same message,
so it is the run-time error `negativePower`.

`Allowed`, the statement of soundness, permits `negativePower`. It does not
permit `outside`, so an evaluated `x // -1` on the least `Int` is a case that
the proof of the scalar fragment has to settle when the proofs return
(ADR-2026-12-13-1321). The fragment itself keeps its operators: the new ones
are not in it.

## Names

A struct or a function of the program named `Int8` takes the name from the
number type. `Byte` is resolved after parsing, when the program's structs are
known, since nothing in the type `UInt8` recalls the spelling. A variable
named `Byte` therefore does not hide the type in a later annotation, as it
does for the other names.

A method of a number called by its name, such as `x.__add__(1)`, is outside
the subset (#1114), and a name that the type lacks is `unknownAttribute`.
