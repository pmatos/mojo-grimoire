# Current decisions: semantics, the order inside a place

This page continues [semantics-error-order.md](semantics-error-order.md)
with the order in which a place is typed, from its variable outward, and
in which the errors of its subscripts are reported.

The compiler types a place from its variable outward (#96 part 10, #142,
#227), probed on the pin (`order/place_*`): the variable, then each
field and each subscript in turn. A subscript is checked once the place it
indexes is typed: a type that cannot be indexed comes first, then the
index's own expression, then the index's misfit. So an unknown variable
comes before its index's type, `zz[True]`, an unknown field before an
index after it, `l[0].nope[zz]`, and a subscript of a struct that
declares neither `__getitem__` nor `__setitem__` before its index,
`p[zz]`. An assignment types its target place in full before the value
it assigns: `p.nope = zz` is `unknownAttribute`, and `p[0] = zz`
`notAList`. The index's own expression is checked in full, its implicit
copies included, before the index's misfit, as a call's argument's own
expression is (#356, `rejected/index_own_*`): `xs[idM(m)]`, with `idM(var x: M)` and
`M` not implicitly copyable, is `implicitCopy`, and `xs[idM(M(True))]`
`noMatchingMethod`. Only the copy of the value that a call returns a
reference to comes after the misfit: `xs[same(m)]` is `noMatchingMethod`.

The checker checks a place's indices as before (`indicesOf`). When that
fails with an error of the type phase, the place is typed in the
compiler's order first (`typePlace`), and its error comes first
(`checkIndices`). An assignment types its target, `placeTy`, before it
checks the value. A subscript of a prelude name, `len[0] = 5`, is
`immutablePlace` once its index expressions' own errors
are reported, before the index's misfit and before the value: `len[zz] = 5`
is `unknownVariable`, and `len[True] = 5` and `len[0] = zz` are
`immutablePlace` (#431). A read of a subscript of a struct that declares
`__setitem__` but no `__getitem__` is `missingMethod` of its getter
(`missingGetter`), reported once the receiver is typed and before the
index, in `indicesOf` and in `typePlace` alike (#298). A place through
a subscript of a struct that declares `__getitem__`, or both, has no
type in the model, which types such a subscript only as a call (#198):
it keeps the index's error and the target's mutability
(`throughGetter`). An index of a list or an array that is neither a
place nor a literal is checked with its copies on, and its misfit comes
after its own errors (`resultCopyLast`).
