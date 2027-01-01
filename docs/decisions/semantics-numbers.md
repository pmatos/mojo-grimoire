# Current decisions: numbers

This page continues [semantics.md](semantics.md) with the number types: the
integers of each width and the scalar of `DType.bool` (#1331), and the
floating-point types (#1028). The rule that the compiler follows, with the
probes it comes from, is in
[the integers feature](../../tests/sweep/integers/README.md),
[the floats feature](../../tests/sweep/floats/README.md) and
[the literal-types feature](../../tests/sweep/literal-types/README.md).

## One type for every number

`Ty.num` holds a `NumTy`, an integer kind, a floating-point format or the
boolean scalar, and `Int` is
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

A float literal is `Expr.num` of `Number.literal`, its exact number, until it
takes a type; `Float64` where nothing gives it another. One that is given a
type with no fractions stays under the conversion to it, where the checker
finds the constraint that the compiler reports.

A constraint of a number's operator, such as `x & y` on two floats, is found
in the instantiation phase (`binaryConstraint`, `unaryConstraint`), since the
compiler reports every error in the types of the program before it.

## What the running program does not settle

The human ruled on 2026-12-13 and 2026-12-20 that an operation whose result
differs between builds is outside the subset, and only when it is evaluated.
The outcome is `outside`, exit 3, as for
[a length above `Int.MAX`](semantics-interpreter.md#the-interpreter):

- a comparison, `//` or `%` of two 8-bit floats, and their other operators
  where overflow gives the largest number in one build and no number in
  another;
- a float converted to an integer type that does not hold it;
- a shift by a count below zero or at least the width;
- `/` with a zero divisor;
- the least value of a signed type divided by -1, where
  `IntDivision.settled` says that builds differ. On constants `//` and `%`
  give the wrapped result. The quotient of `Int128` and `Int256` read from
  a list differs between builds, while the one read from a parameter does
  not; the model gives the wrapped result for both.

A negative exponent is no such case. Every build stops with the same message,
so it is the run-time error `negativePower`.

`Allowed`, the statement of soundness, permits `negativePower` and
`outside`, so an evaluated `x // -1` on the least `Int` is no exception to
it ([semantics-soundness.md](semantics-soundness.md)). The scalar fragment
keeps its operators: the new ones are not in it.

## Ranges

The type of a range's elements is part of its internal name
(`RangeType.name`), so ranges over two types never mix
([stored ranges](semantics-list-ranges.md#stored-ranges)). The first bound
gives the type, and inference expects it of the later ones, which is how
their literals take it. A floating-point range is stored as written and
counts its elements in `idx`. Lengths are exact, by
[D-0008](../conformance/decision-log.md#d-0008-a-range-whose-start-and-end-lie-263-apart-aborts-provisional),
whatever the width.

A range over floats whose number of elements no `Int` holds is `outside`,
since it has no result that every build gives. An element that a loop visits
rounds once (`FloatRange.element`), as in every build, and a subscript
`r[i]` rounds its product and then its sum (`FloatRange.index`).

## One rounding or two

`a * b + c` over `Float64` or `Float32` rounds the product and then the sum,
as written. The compiler's default, `--fp-mode contract=fast`, lets the
optimizer merge the two into one operation that rounds once, across
statements too. It does so in some places only, so
`5.0 * 0.1 + 0.1` is `0.6` between constants and can be
`0.6000000000000001` between values known only at run time. Some sums are
merged at `-O0` too.

The human ruled on 2026-12-22 that the model rounds twice. No rule of the
language says which sums are merged, so the model cannot follow the
optimizer. Rejected: stopping `outside` wherever the two results differ,
which would refuse ordinary sums of products, and would have to track which
values came from a product.

So every build that the scripts compare passes `--fp-mode contract=off`
(`FP_MODE` in `scripts/conformance_compiler.py`), at every optimization
level, and the results must be equal to the last digit. A difference that
the flag removes is contraction and no bug. The human withdrew
[D-0026](../conformance/decision-log-d0026.md) and
[D-0031](../conformance/decision-log-d0031.md) as compiler bugs on the same
day, since the flag removes both. A tolerance would hide small
bugs, and a changed last digit can also turn a comparison round.

## Complex numbers

`std.complex` (#2507) is a struct in Mojo, `Parse/ComplexSource.lean`, written from the
rule in [`tests/sweep/complex/README.md`](../../tests/sweep/complex/README.md). The
library itself calls `fma`, so the fused steps there are operations of the program and no
contraction: change none of them to `a * b + c`. No other part of the model knows the
type, but for three things.

- The square root in `norm` has a name of its own, `complexRoot`. It is the `sqrt` of
  `std.math`, but takes no integer.
- At compile time a square root needs a finite argument that is not negative
  (`Comptime.finiteRoots`), also that of `std.math`. The human ruled on 2026-12-30 that this limit is a
  compiler bug, so the model is to give the result of a run once the decision log has the entry
  ([record](../conformance/compiler-bugs/issue-2507-constant-sqrt.json)).
- A file that does not import `ComplexSIMD` or `abs` has them under names between backticks
  that no program needs (`Name.unwritten`, `complexStruct`), so its own names stay free. Only a
  program that writes the private character U+E00A itself reaches them (`syntax-forms/pu_*`).

The exponential of a complex number is outside the subset, since it needs a sine and a
cosine, whose last digit the machine's C library decides
([math](../../tests/sweep/math/README.md), point 9).

## Names

A struct or a function of the program named `Int8` takes the name from the
number type. `Byte` is resolved after parsing, when the program's structs are
known, since nothing in the type `UInt8` recalls the spelling. A variable
named `Byte` therefore does not hide the type in a later annotation, as it
does for the other names.

A method of a number called by its name, such as `x.__add__(1)`, is outside
the subset (#1114), and a name that the type lacks is `unknownAttribute`.
