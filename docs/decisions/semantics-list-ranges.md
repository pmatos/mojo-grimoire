# Constructing a list from a range

This continues the [list initializer rules](semantics-lists.md#lists).

- `List[T](range(…))` with one, two or three `Int` arguments, the end, the
  start and the end, or a step too, is the list of the range's `Int`s,
  from the start, 0 by default, by the step, 1 by default, up to the end
  and without it, or down to it for a negative step; a step of 0 gives
  `[]`. The human initially limited `range` to the argument of
  `List[T](…)` (#121), including an explicit `xs.__init__(…)` that builds
  one (#1222). [Range loops](semantics-loop-exits.md#range-loops)
  now use the same bounds directly (#1029). Other uses of `range`,
  as in `var r = range(3)`,
  `len(range(3))` or `range(range(3))`, are outside the subset, exit 3
  ([semantics-subset.md](semantics-subset.md#outside-the-subset), #180),
  though the compiler accepts the first two. A function or a struct of the program, or a variable in scope,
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
  that changes their list invalidates them. Then a constant index out of
  an array's or an `Int`'s range, then the literal, `noMatchingInit`
  again, then a negative constant index of a `List`, which fails as a
  call: between the literal and a constant index into an array, the
  compiler's order depends on the optimization level, and is left
  undefined (#331), and the model follows `-O3`'s, which reports the
  index first whichever of the two is written first (#339). An argument
  that holds a string literal or a call of `range`, at any depth, is
  outside the subset, whatever error comes first (#180). The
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
