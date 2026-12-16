# Range values and list construction

This continues the [list initializer rules](semantics-lists.md#lists).

## Stored ranges

The three overloads of `range` give distinct, implicitly copyable,
register-passable structs (#239). A range is a value regardless of how
it is used. Constructing it visits no elements. Both the default build
and `-O0` of the pin agree on the following observations.

| Call | Integer fields after construction |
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
`var r = range(3)` the binding `ref x = r.end.copy()` copies an
`Int`. Like `ref x = n.copy()` with `var n = 1`, both compiler builds
accept this while the model still reports `notAReference` (#124).
An access such as `r.copy().end` uses a temporary receiver and remains
outside (#206). A successful `List.index` search already provides a
fresh integer slot (#1473). Thus `range(xs.index(5).copy())` can
take its end from that slot under the ordinary raising-call rules.

A positional subscript, slice or explicit `__getitem__` on a range
in an expression remains outside the subset while #239 settles the
upper bound. With
`var r = range(3)`, both ordinary builds print 3 for `print(r[3])`.
With assertions enabled the call stops at "index out of range". A
negative index such as `r[-1]` gives −1 with and without assertions.
Accessing an element of an array of ranges is an array subscript.

A loop or list construction takes a fresh snapshot of the fields.
A nonzero `idx` exhausts a strided range. Writing zero to `step`
after construction repeats the first element while `start > end`,
and gives no elements otherwise. The
[remaining boundaries](semantics-subset.md#outside-the-subset)
include writes and references to fields of the forms with no explicit
step. A write can make traversal cross the signed boundary, where
the optimization levels disagree. The ruling is pending on #239.

## Explicit iteration

The pin supports both `next(r)` and `r.__next__()` on a mutable range
(#239). Either gives the current integer and updates that same range.
A call on an array element changes the element. A transfer of the
register-passable range leaves it in place, so `next(r^)` advances
`r` too. A direct `ref x = next(r)` or `ref x = r.__next__()` puts
the result in a fresh integer slot. Updating `x` leaves `r` alone.
Access through a temporary receiver, such as `iter(r).curr`, still
falls under #206.

The step adds one to `curr` or `start` for the first two forms.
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
  `r.__next__()` or `r.end`, including through an inferred local.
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
  that changes their list invalidates them. The same check applies to
  changes made by getters evaluated late (#1463). Then a constant index out of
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
computes its length and any one element by position with mathematical
integers, without allocating the list. Both list construction and the
positions of a strided slice use this arithmetic. Only list construction
from a range checks the whole length against the fuel before starting.
