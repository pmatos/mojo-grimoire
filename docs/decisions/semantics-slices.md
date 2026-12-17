# Current decisions: semantics, slices

This page continues [semantics-lists.md](semantics-lists.md) with slices,
`p[a:b:c]` (#1225).

## A slice is a call of the getter

A slice is the call of `p`'s getter that Mojo makes: an `Expr.method` whose
arguments are the written parts, in order, and whose name records which
parts they are (`MojoGrimoire.Core.Slice`). The name holds `[` and `:`, so
no program can write it. No constructor of the syntax is new, so no pinned
statement changes. Rejected: a constructor of its own, which would change
the pinned definitions of the syntax.

A part that is the literal `None` is dropped. A part whose type is `None`
is marked by inference, and a start or an end written as a list literal is
marked by the parser. Without the second mark, inference would take `[k]`
for `k`, where the pin reports that no initializer fits.

A slice that is assigned or augmented is a call that the checker only
rejects. The assigned value is dropped, because the pin does not look at
it.

## Strided slices

A slice with a step that is written and is not `None` is strided. It gives
a new `List` of copies of the elements, at the positions that
`Slice.indices` gives. A step of 0 gives an empty list. The elements must
be `Copyable`, else `noMatchingMethod`, for a read and for a store alike.

## String slices

A contiguous positional slice of a stored String requires a choice
of unit. Both a read and a write give `ambiguousStringSlice` under
the [String ruling](conformance-classes.md#string-units) for #238.
A read with an integer stride gives `noMatchingMethod`, even when the
step is 1. A nonempty list literal of integers as a bound reaches
the ambiguity before the optional integer initializer is tried.
Thus `s[[0]:1]` and `s[[0, 1]:1]` both give `ambiguousStringSlice`.
An empty literal or one containing a Boolean fits no getter. Neither
does such a literal as an index, even a singleton such as `s[[0]]`,
in a read, write or reference binding. This settles the String case
of #1289.

## What exits 3

- A contiguous slice of a `List`. It gives a `Span`, which the model does
  not have yet. It is rejected where its parts do not fit.
- A contiguous slice of an `Array`, a slice of an `Int` and a slice of
  a struct with a `__getitem__` (#1289).
- A `ref` bound to the list that a strided slice gives (#124).
- A trailer after a slice, such as `xs[0:3:2][1]`. The slice is a value
  that is not a place (#206).

Programs that exit 3 stay out of the conformance suite.
