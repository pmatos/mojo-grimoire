# Current decisions: semantics, the methods of a list

This page continues [semantics-lists.md](semantics-lists.md) with the
methods of `List[T]`. The human ruled on 2026-12-10 that the model follows
the compiler on every method that it accepts on a list, running it where
the compiler runs it and giving its error where it rejects it (#427).
Rejected: marking the methods beyond `append`, `pop` and `copy` as
outside the subset (exit 3) until they are modelled, which the agents had
recommended; the human chose to model them now.

## The methods modelled

- `append`, `pop()`, `pop(i)`, `__eq__` and `__ne__` (#236), and the
  built-in `len`, which a function named `len` hides (#40), and a variable
  or a parameter in scope too (#176), which calls its struct's `__call__`
  when it declares one (#191). `pop()` takes
  its list `mut`, removes the last element and gives it back as an owned
  value of the element type. On an empty list it fails at run time, as the
  compiler's bounds check does. `pop(i)` removes and gives back the
  element at the `Int` index `i` (#58). Its index is evaluated before the
  list is read, and is checked only at run time: a negative index, even a
  constant one, fails as out of bounds, as the stdlib's `check_bounds`
  does. `pop` has several overloads, so a wrong call of it, a wrong number
  of arguments or a list that may not change included, is
  `noMatchingMethod`, as the compiler reports "no matching method" (#88,
  #169). An index must be an `Int`: an index of a list or an array calls
  `__getitem__`, which has several overloads too, so one that is no `Int`
  is `noMatchingMethod`. A list literal index reports that misfit before
  its elements' implicit copies (#386). A literal of `Int`s of the wrong length, as an
  index or the argument of `pop`, still fails SIMD's constraint
  (`noMatchingInit`, see [semantics-lists.md](semantics-lists.md)). An
  index `xs[i]` made only of integer literals, negation,
  `+`, `-`, `*`, `//` and `%` is computed when the program is compiled,
  and is rejected when it is negative (`negativeIndex`). `//` and `%` round toward negative infinity
  and give 0 for a zero divisor, as the compiler does.
- `copy()` ([semantics-lists.md](semantics-lists.md#lists), #410, #428).
- `insert(i, v)` takes its list `mut`, a `read` `Int` and a `var`
  element, and gives `None` (#427). It puts `v` before the element at `i`,
  or at the end when `i` is the length; any other index, a negative one
  included, fails at run time, as the stdlib's bounds check does ("index
  -1 is out of bounds, valid range is 0 to 2" for a list of two).
- `clear()` and `reverse()` take their list `mut` and nothing else, and
  give `None`. `clear` empties the list and destroys its elements, the
  first first, before the call returns; `reverse` destroys nothing.
- `__len__()` gives an `Int` and `__bool__()` a `Bool`, and take their
  list `read`, so a `read` parameter may call them.
- `count(v)` and `__contains__(v)` take their list and `v`, an element,
  `read`, and give an `Int` and a `Bool`. A transfer `p^` passed as `v`
  borrows `p`, as for any `read` parameter (#84). They need elements that the
  model compares as a list's `__eq__` does: `Int`, `Bool`, and arrays and
  lists of those. The compiler requires the element type's conformance to
  `Equatable` and calls each element's `__eq__`; for a struct element
  they stay `unknownAttribute`, as `__eq__` does, until conformances come
  with #194.
- `__getitem__(i)` with one argument is the subscript `xs[i]`, which the
  compiler's subscript calls: inference makes it that subscript
  (`MojoGrimoire.Parse.listSubscript`), so it is checked, located and run
  as `xs[i]` is, a constant negative index and a `ref` or `mut` use
  included. With any other number of arguments, or an index that is no
  `Int`, it is `noMatchingMethod`, since the getter has several
  overloads. A member, a subscript or a transfer of its result, and its
  use as the target of an assignment, are not read yet: the parser
  takes it as a value that is no place (#206). A `ref` bound to it on a
  transferred receiver, `xs^.__getitem__(i)`, may still be changed through,
  where the compiler gives `immutablePlace` (#931).
- A method with one signature reports a wrong number of arguments as
  `arityMismatch` ("invalid call to 'clear': unexpected argument") and an
  argument of the wrong type as `typeMismatch`; a method that takes its
  list `mut` on a list that may not change is `immutablePlace` ("invalid
  use of mutating method on rvalue"). As for the other calls, a wrong
  number of arguments comes first, then a list that may not change, then
  an argument of the wrong type, and only then a receiver or an argument
  that is not initialized.

## Not yet modelled

The compiler's other methods on a list stay `unknownAttribute`, where the
compiler accepts them, until the sub-issues of #427 cover them:

- `extend`, with its overloads that take a list, a `Span` (an array
  converts to one) or, on a list of `Int`s, an `Int` (#907).
- `__add__`, `__iadd__`, `__mul__` and `__imul__` by name (#908), with the
  operators `+`, `+=`, `*` and `*=` of #188.
- `capacity()` and `reserve(n)`, which need the capacity of a list and
  the stdlib's growth policy (#909).
- `swap_elements`, `shrink`, `resize`, `unsafe_get` and `unsafe_set`,
  which do not check their indices or sizes in the default build: what
  they do out of range waits for a ruling (#910).
- The methods whose types the model lacks: `index` (which raises),
  `try_index` (an `Optional`), `__iter__`, `__reversed__`, `__hash__`,
  `write_to`, `write_repr_to`, `byte_length`, `unsafe_ptr`,
  `unsafe_take_allocation`, `__getitem__` of a slice, the keyword form of
  `resize`, an explicit `__init__` or `__deinit__`, and the private
  methods and fields such as `_len`. Whether they exit 3 until their types
  come waits for a ruling (#911).
- `xs.__getitem__(i)` as an assigned place, changed in place, transferred
  or before a field or a method (#913, #206). The methods of an `Array`
  are #912.
