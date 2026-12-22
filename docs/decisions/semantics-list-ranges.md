# Range values and list construction

This continues the [list initializer rules](semantics-lists.md#lists).

## Stored ranges

The three overloads of `range` give distinct, implicitly copyable,
register-passable structs (#239). A range is a value regardless of how
it is used. Constructing it visits no elements. Both the default build
and `-O0` of the pin agree on the following observations.

| Call | Fields after construction, for integers |
| --- | --- |
| `range(b)` | `curr = 0`, `end = max(0, b)` |
| `range(a, b)` | `start = a`, `end = max(a, b)` |
| `range(a, b, s)` | `start = a`, `end = b`, `step = s`, `idx = 0`. A zero step instead sets the first three fields to 0, 0 and 1. |

Even when their elements coincide, two different forms do not
convert to each other. The inferred type includes the form and
scalar type. Its internal name contains `$`, unavailable in an
identifier, so a struct named `_ZeroStartingRange` in the program
cannot collide with a library type. Diagnostics omit the parameter.
The source printer works on the original calls.

An assignment, `r.copy()`, `r^`, `iter(r)` and `r.__iter__()` give independent
values. A direct `ref x = r` or `ref x = r^` aliases the range.
With `ref x = r.copy()` or `ref x = iter(r)` the copy has its own
mutable storage. Binding a reference directly to a constructor or
to `r.__iter__()` gives `escapingReference`. The library initializer called
as `r.__init__(…)` returns a new value of that form and leaves the
receiver unchanged (#1222). A plain receiver supplies only its type.
An index in the receiver runs before the arguments, and an indexed
receiver must be initialized. The strided initializer accepts a fourth
argument for `idx`. Calling `r.__deinit__()` leaves the value intact.

The type of the copy matters. With `var rs = [range(3)]` the binding
`ref x = rs[0].copy()` gives independent storage for the range. With
`var r = range(3)` the binding `ref x = r.end.copy()` or `ref x = r[1].copy()`
copies an `Int`. Like `ref x = n.copy()` with `var n = 1`, both compiler builds
accept this while the model still reports `notAReference` (#124).
An access such as `r.copy().end` uses a temporary receiver and remains
outside (#206). A successful `List.index` search already provides a
fresh integer slot (#1473). Thus `range(xs.index(5).copy())` can
take its end from that slot under the ordinary raising-call rules.

A loop or list construction takes a fresh snapshot of the fields.
A nonzero `idx` exhausts a strided range. Writing zero to `step`
after construction repeats the first element while `start > end`,
and gives no elements otherwise.

## Editing the fields

The fields of all three forms are ordinary `Int` places. A reference
to a field follows it across assignment of a fresh range to the same
slot. A `mut` argument can update it. A reference to the field's
integer lane, such as `ref x = r.end[0]`, still gives
`escapingReference` ([integer indexing](semantics-int-index.md)).

In `var r = range(2, 20)` followed by `r.start += next(r)`, the call
returns 2 and changes the start to 3 before the addition reads it.
The assignment stores 5. The same holds for a reference to the field.
An index in an augmented target is evaluated once. After
`var counter = range(2)` and `var rs = [range(2, 9), range(4, 9)]`,
`rs[next(counter)].start += next(rs[next(counter)])` visits slots 0 and 1
([references](semantics-references-calls.md)).

Only construction clamps the end of a one- or two-argument range.
After a write, these ranges advance by one until `curr` or `start`
equals `end`. The value after `Int.MAX` is `Int.MIN`. For example,
after setting the position to `Int.MAX` and the end to `Int.MIN + 1`,
the two values are `Int.MAX` and `Int.MIN`. The
[human ruling](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7763586642)
treats their omission in optimized loops as a compiler bug
([D-0032](../conformance/decision-log-d0032.md)). A three-argument
range with an explicit stride of one still stops when `start >= end`.

## Range subscripts

Both `r[i]` and `r.__getitem__(i)` locate the receiver, evaluate the
index and then read the current fields. The one-argument form gives
`i` even after `curr` advances. The other forms give `start + i` and
`start + i * step`, respectively, with wrapping `Int` arithmetic.
For example, after `var r = range(1, 21, 2)`, `r[next(r)]` gives 5.
Here `next(r)` returns 1 and advances `start` to 3 before the getter reads it.
The getter itself changes nothing.

In `r[i][0]`, computing the integer before the lane index fixes its
value. Discarding that result still runs both indices and needs no
storage for the integer. A [call returning a reference](semantics-references-calls.md)
can use that integer as its temporary argument. In
`same(r[next(r)])[0]` the call runs once at that operand and the
lane uses the location it returns.

This arithmetic also applies when the index is negative, reaches
the length or exceeds it, including an exhausted strided range with
nonzero `idx`. With `var r = range(3)`, `r[-1]` gives −1 at all
settings. The ordinary builds from `-O0` to `-O3` give 3 for `r[3]`.
The build with `-D ASSERT=all` stops at "index out of range". The
[human ruling of 2026-12-16](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7761128221)
takes the ordinary result because the getter computes a number without
accessing indexed storage. Lean guards cover these cases separately
from the suite. Indexing an array of ranges still checks the array
index, as does indexing the [integer result](semantics-int-index.md).

A Boolean, a list literal (even `[]` or `[1]`) or a slice fails to
convert to an index, giving `typeMismatch`. An error in the index
expression comes first. The same applies in a reference binding, a
nested subscript and an assignment. A direct `ref x = r[i]` or
`ref x = r.__getitem__(i)` gives `escapingReference`. Passed by
reference to a function, the result is an immutable temporary,
including when transferred. Thus `next(r[0])` gives `immutablePlace`.
In `next(r[0][0])`, however, the second index supplies a
[lane temporary](semantics-int-index.md#an-index-of-an-int) (#222).
The lane must fit the parameter before the write-back is checked,
so this gives `typeMismatch`. An `Int` is no iterator.

There is no setter. An attempt to assign to `r[i]` gives
`immutablePlace` after typing the index and before the assigned
expression. In `r[i][0] = e` the integer lane setter first types
`e`. Thus `r[0] = missing` gives `immutablePlace`, while
`r[0][0] = missing` gives `unknownVariable`. In an augmented
assignment the index of the range is checked before any subsequent
lane index, even if a call there returns a reference. One earlier gap in error
order also affects ranges. In `r[missing].bad[0] = 4` the pin reports
the unknown index before the unknown field. The model still reports
the field first, as it does for arrays and lists (#1479).

When a range hides the name `List` or `Array`, the brackets still
apply to a value (#232). With `var List = range(5)` and `var i = 1`,
`List[i]()` tries to call the integer element. A missing name in the
call's arguments comes before `missingMethod`. A subscript in the
index, as in `Array[List[i], 1]` with both names hidden, supplies the
first index. The inner getter checks its own parameter before the
outer getter gives `arityMismatch`. A subscript in an annotation has
a separate [open case](https://github.com/pmatos/mojo-grimoire/issues/1522).
The [subscripts written like collection types](conformance-classes-types.md#a-variable-named-list-or-array)
of #232 keep their index error when used as a loop source. For
example, with `List` bound to a range, `for i in List[missing]:`
gives `unknownVariable`, even if the expression is bound first.
Ordinary value subscripts still give the element type during the
[subset check](semantics-subset.md). Thus `for i in List[True]:`
is excluded as a loop over an integer before the index is checked.
In ordinary subscripts such as `r[Int]` the model still treats type
names as variables ([#1514](https://github.com/pmatos/mojo-grimoire/issues/1514)).
For a range element's integer lane, errors in the index come before
an earlier argument's conversion to a printable value. The same
ordering for other integer lanes remains open
([#1515](https://github.com/pmatos/mojo-grimoire/issues/1515)).

## Remaining length

`len(r)` and `r.__len__()` give an `Int` from the current fields of
any of the three ranges (#239). Neither consumes an element. A later
read sees the effect of `next`, a field write or a write through an
alias. For example, with `var r = range(5, -2, -2)`,
`print(len(r), next(r), r.__len__())` prints `4 5 3`. Both length
results are values. A `ref` parameter may borrow one, a `mut`
argument gives `immutablePlace`, and `ref n = len(r)` or
`ref n = r.__len__()` gives `escapingReference`. Errors in the
arguments come first. An extra argument gives `noMatchingInit`
on the free function and `arityMismatch` on the method. A local
or function named `len` hides the builtin.

In `ref n = len(len(r))` the outer call takes an `Int`. This still
reports `notAReference`, as does `ref n = len(7)`. The general
[binding gap](https://github.com/pmatos/mojo-grimoire/issues/124#issuecomment-7778584360)
can also mask an error inside a nested argument, for example in
`ref n = len(r.__len__(ghost))`.

The unit-step forms count the distance to the end in the direction
of increasing values, [including a wrap](#editing-the-fields).
A strided range has length zero if `idx` is nonzero, the end is
reached or the stride points away from it. Otherwise divide the
distance by the magnitude of the stride and round up. A zero step
at construction gives the empty range. After a write of zero to
`step`, both lengths are zero even when `next` keeps returning the
same element. The signed count uses [ceiling division](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L2414-L2427)
and division by zero gives zero.

Count with mathematical integers, independently of the fuel for
building a list. A representable length is exact even when the
distance or the magnitude of the stride overflows
([D-0008](../conformance/decision-log-d0008.md),
[human ruling](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764005689)).
This applies to narrower element types too when #1331 makes them
available. For example, the distance from `Int8(-128)` to `Int8(127)`
is 255. Only an [evaluated request](semantics-subset.md#outside-the-subset)
for a length above `Int.MAX` remains unresolved. A range can start
larger than that and yield a representable count after a step. With
`range(Int.MAX, Int.MIN, -2)` one step leaves exactly `Int.MAX`.

## Explicit iteration

The pin supports both `next(r)` and `r.__next__()` on a mutable range
(#239). Either gives the current integer and updates that same range.
A call on an array element changes the element. A transfer of the
register-passable range leaves it in place, so `next(r^)` advances
`r` too. A direct `ref x = next(r)` or `ref x = r.__next__()` puts
the result in a fresh integer slot. Updating `x` leaves `r` alone.
Access through a temporary receiver, such as `iter(r).curr`, still
falls under #206.

The step adds one to `curr` or `start` for the first two forms,
[wrapping at the signed limit](#editing-the-fields).
The strided form adds `step` to `start`, even when that takes it
past the excluded end. Crossing a signed `Int` limit wraps the sum
and sets `idx` to one. Any nonzero `idx` keeps the cursor exhausted,
even after a write to `start`. Otherwise the live bounds and direction
determine whether an element remains. A loop and `List[Int](r)`
snapshot the remaining elements and leave this cursor where it was.

On exhaustion the call raises `StopIteration` before changing anything.
Both spellings follow the [raising-call rules](semantics-returns.md#error-handling).
An error inside an argument comes before the call's own mismatch.
A temporary such as `next(iter(r))` gives `immutablePlace`, and a
mutable integer, Boolean or value of type `None` supplied to `next`
gives `typeMismatch`. Thus `next(print(1))` gives `immutablePlace`,
while `var q = print(1)` followed by `next(q)` gives `typeMismatch`.
The [literal `None` itself](semantics.md) is still unbound (#183).
The free functions each take one argument. Wrong arity gives
`arityMismatch` for `next` and `noMatchingInit` for `iter`.
An integer, Boolean or value of type `None` also fits no overload of `iter`. A variable or
declaration named `iter` or `next` hides the corresponding builtin.

Two gaps remain in programs with these calls.

- A range of Boolean elements fails a numeric constraint at
  instantiation. Before then, the model uses `Bool` for the element.
  In a raising function, `var r = range(True)` followed by
  `print(-next(r))` therefore gives `missingMethod` instead of the
  pin's `violatedConstraint`. The same issue arises with
  `r.__next__()`, `r.end`, `r[0]` or `r.__getitem__(0)`, including
  through an inferred local.
  The pin still reports `missingMethod` on an ordinary `Bool` in
  the same scope. Preserving the element's distinct type during
  inference is a separate
  [part of #239](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7760210944).
  An explicit `var x: Bool = r.end` converts the element to a
  `Bool`. With an `Int` annotation the pin instead reports a
  `typeMismatch` and names `Scalar[DType.bool]`.
- If an earlier argument creates a temporary and a later one raises,
  the model can miss the temporary's destruction (#1489). This also
  happens with a raising function or a failed list search in place
  of `next`.

## List construction

- `List[T](range(…))` with one, two or three `Int` arguments, the end, the
  start and the end, or a step too, is the list of the range's `Int`s,
  from the start, 0 by default, by the step, 1 by default, up to the end
  and without it, or down to it for a negative step; a step of 0 gives
  `[]`. The human initially limited `range` to the argument of
  `List[T](…)` (#121), including an explicit `xs.__init__(…)` that builds
  one (#1222). [Range loops](semantics-loop-exits.md#range-loops)
  use the same bounds (#1029). Since #239, both also accept a stored
  range. A function or a struct of the program, or a variable in scope,
  named `range` is used instead; called, a variable is rejected as
  `missingMethod`, as the compiler reports that its type has no
  `__call__` (#176). Any other iterable that
  the compiler accepts as the one argument of `List[T](…)` stays outside
  the subset. The arguments are evaluated from left to right, as `read`
  arguments of type `Int`, so a place among them is read once all are
  evaluated, and a literal `[e]` is the `Int` `e`. `T` must be `Int`.
  Errors come in the order of the compiler's passes, which differs from
  the order of the arguments. First, an error of typing in any argument:
  an unknown name or attribute, or a misfit of a call inside it. Then a
  misfit of `range`, `noMatchingInit`: a wrong number of arguments, an
  argument that is not an `Int`, though it is uninitialized or reads such
  a value or a constant index out of range, or a `T` other than `Int`: every argument is typed before any
  is read. An open literal is a misfit too, unless every element that is
  not a literal, at any depth, is an `Int` and, as the first argument, it
  is not empty and its first element, at any depth, is not an empty
  literal: the compiler takes such a literal for an `Int`, and fails only
  when it instantiates the call.
  Then a use of an uninitialized or invalidated value; the elements of a
  literal are read late, as an operation's operands, so a later argument
  that changes their list invalidates them. A late getter that changes
  their list invalidates them as in any operation's steps (#1582): such a
  literal is built as a call of its elements, so `range(1, [xs[0], m[xs]])`
  is `invalidatedReference`, while `range([xs[0], 1], m[xs])` reads
  `xs[0]` before the getter runs and is `noMatchingInit`. Then a constant index out of
  an array's or an `Int`'s range, then the literal, `noMatchingInit`
  again, then a negative constant index of a `List`, which fails as a
  call: between the literal and a constant index into an array, the
  compiler's order depends on the optimization level, and is left
  undefined (#331), and the model follows `-O3`'s, which reports the
  index first whichever of the two is written first (#339). An argument
  that holds a string literal at any depth is outside the subset,
  whatever error comes first (#180). A nested call such as
  `range(range(3))` gives `noMatchingInit` because its argument is a
  range. The
  compiler reports the misfits as "no matching function in call to
  'range'" or "no matching function in initialization", and the literal
  as "function instantiation failed"; the suite maps each to
  `noMatchingInit`, the first by the ruling of 2026-11-19 (#121). The
  order is
  [semantics-error-order.md](semantics-error-order.md#the-order-of-the-instantiation-phase). The list is the one that unbounded
  arithmetic gives, also at the extreme values of `Int`. A non-empty range
  whose start and end lie exactly 2^63 apart aborts on the compiler, a
  compiler bug by a provisional ruling ([D-0008](../conformance/decision-log.md)):
  the model builds the list, which Lean tests pin, since the suite cannot
  record the abort cleanly. A range longer than the fuel, such as
  `range(9223372036854775807)`, runs out of it before the list is built
  (`outOfFuel`); the compiler fails to allocate it, depending on the
  machine's memory, so no suite program holds one, and Lean tests pin the
  model.

The range's bounds are read once. The shared `Core.IntRange` (#1029)
computes its length and any one position with mathematical integers,
without allocating the list. For a unit-step snapshot with the end
behind the cursor, add 2^64 to the end for that calculation and wrap
each element to `Int`. A strided slice uses the unbounded positions
directly. Only list construction from a range checks the whole length
against the fuel before starting.
