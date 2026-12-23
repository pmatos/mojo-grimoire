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

## Contiguous slices

A contiguous slice of a stored `List`, `Array` or view gives a view, `Span`.
The rule is in `tests/sweep/views/README.md`. The model builds it from two
things that it had:

- The type of a view is that of an iterator over a list, `Ty.listIter`, with
  an access of its own that says whether the view can change its elements. The
  value holds the place of the list, a start and a length.
- A variable that holds a view is bound as a `ref` to the elements, so the
  checks of a reference hold for it without a second copy of them. What
  differs is in `Check/ViewAccess`: a use counts as an access, and the
  variable can be assigned another view.

Rejected: a struct type with a pointer field, whose origin no check of the
model would see, and a constructor of its own in the syntax, which would
change the pinned definitions.

## `Slice` values and slices of structs

A `Slice` is a struct that the program declares when it uses one, as a type
of tuples is, under a name that no program can write. Its parts are three
`Optional[Int]`. A slice of a struct makes one and calls the getter or the
setter with it. A list that is indexed by a `Slice` is a strided slice of
its parts, so it gives a new list, also without a step. A bound that is an
`Optional[Int]` is marked in the name of the call, as one of type `None` is.

An array has one getter that takes a slice, so a part of it that does not
fit is `noMatchingInit`, where a list and a view give `noMatchingMethod`.

## What exits 3

- A view of a value that no variable holds, and a generic value whose parts
  are views.
- A slice of an `Int`, and one of a struct with a bound that is no integer:
  the pin's error, "cannot be converted from slice literal", has no class.
- A struct with several getters (#417), and `Slice.indices`.
- A `ref` bound to the list that a strided slice gives (#124).
- A trailer after a strided slice, such as `xs[0:3:2][1]`. The slice is a
  value that is not a place (#206).

Programs that exit 3 stay out of the conformance suite.
