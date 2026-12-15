# Current decisions: argument exclusivity

This page continues [references](semantics-references.md) with the rules for overlapping arguments.

A location passed `mut`, including a `mut self` receiver, must be
exclusive: it may not overlap another location of the same call. Every
other borrow is immutable, and two immutable borrows may overlap. A
`ref` parameter promises read-only access, so the nightly
1.4.0.dev2026121305 borrows its argument immutably (#381, #1395): after
`ref r = pick(y, z, True)`, passing `r` and `y` to two `ref` parameters is
accepted, and so is a list passed `ref` beside a reference to one of its
elements passed by `read`. A `ref` argument beside the same place passed
`mut` is still `argumentExclusivity`. A binding or returned reference
preserves a `ref` parameter's caller-dependent mutability (#139), so
`get(y) = 4` may store through it. Returning a reference through a
`read` parameter makes it immutable.

A reference with several origins passed by `read`, including `self`, is
an immutable borrow too (#86, #1395): `first(pick(a, b, True), b)` is
accepted.

All elements of a list or array may alias. Distinct fields such as
`a[0].w` and `a[1].k` do not. A list element passed `mut` beside its
list passed `read` or `ref` clashes, as their places overlap: the
nightly rejects `bump(xs[0], xs)`, "aliasing values passed mutably to
'w' argument and passed immutably to 'xs' argument", which retired
D-0017. An element passed `mut` also clashes with another element.

A call that builds its result in a place may not borrow, even
immutably, a place whose change invalidates that destination (#1396):
`l[0] = lfirst(l, b)`, with `lfirst` reading `l`, is
`argumentExclusivity`, "aliasing values passed immutably to 'l' argument
and constructed as a result", and so is `cs[0] = look(cs^)` when `look`
borrows its argument. This retired D-0019 and #685, as the human ruled
on 2026-12-14 (#1393).
