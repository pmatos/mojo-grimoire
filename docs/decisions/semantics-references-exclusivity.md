# Current decisions: argument exclusivity

This page continues [references](semantics-references.md) with the rules for overlapping arguments.

A mutable borrow by `ref`, including `ref self`, must be exclusive
(#381). After `ref r = pick(y, z, True)`, passing `r` and `y` by `ref`
gives `argumentExclusivity`, even if `z` is a temporary. So does
passing a list by `ref` and borrowing an element by `read`. Two
immutable borrows may overlap. A binding or returned reference
preserves a `ref` parameter's caller-dependent mutability (#139).
Returning a reference through a `read` parameter makes it immutable.

A `read` borrow, including `self`, counts as mutable for exclusivity
when several origins all pass on mutability (#86). The compiler rejects
`first(pick(a, b, True), b)` even if `pick` selects `a`. A single origin,
a read-only origin or a copy passed by value permits both reads.

All elements of a list or array may alias. Distinct fields such as
`a[0].w` and `a[1].k` do not. Borrowing a list element by `ref` or
`read` allows an immutable borrow of its list or a place holding it,
as in `inspect(xs[0], xs)`. The callee may change neither. A mutable
borrow of the element still clashes with a mutable borrow of its list
and with another element. Array elements have no exemption.

The compiler accepts a list element passed `mut` beside its list
passed immutably, but what the callee reads depends on optimization.
The fixed compiler rejects this (D-0017), including a `ref` with a
mutable origin once the model parses one (#557).
