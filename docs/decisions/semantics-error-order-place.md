# Current decisions: semantics, the order inside a place

This page continues [semantics-error-order.md](semantics-error-order.md)
with the order in which a place is typed, from its variable outward, and
in which the errors of its subscripts are reported.

The compiler types a place from its variable outward (#96 part 10, #142,
#227), probed on the pin (`order/place_*`): the variable, then each
field and each subscript in turn. A member that a struct lacks, used on
its name, is reported there, before the value, the indices and the
arguments (#1037, `rejected/struct_name_lacks_*`). A subscript is checked once the place it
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
[A literal as an index](#a-literal-as-an-index) has its own order.

The checker checks a place's indices in one walk (`indicesOf`): each
place that a subscript indexes is typed, in the compiler's order, before
its index, so an unknown variable or field, or a type that cannot be
indexed, comes before the index's error, and each index is checked once,
so a nested subscript costs its depth (`checkIndices`, #335).

An explicit copy also checks each index once (#815). The declared type
of the place (`placeTy`) depends on the fields and element types alone.
Only for `None` does `rejectNoneCopy` type the indices, with `typePlace`,
before reporting the missing `copy` method. An unknown name in an index
therefore wins, while an uninitialized index or a constant out of bounds
comes too late. In every other case, including a failed type lookup,
`checkIndices` handles the indices in the usual order. Running both walks
on the same place would double the work at each nested `.copy()`.

An assignment types its target, `placeTy`, before it checks the value.
A subscript of a prelude name, `len[0] = 5`, is
`immutablePlace` once its index expressions' own errors
are reported, before the index's misfit and before the value: `len[zz] = 5`
is `unknownVariable`, and `len[True] = 5` and `len[0] = zz` are
`immutablePlace` (#431). A subscript of a prelude value whose type has
no subscript, such as `None[0] = 5` or `MutAnyOrigin[zz] = 5`, is
`notAList` before its index expressions and its value, as the compiler's
"'T' is not subscriptable" comes first (#890). A read of a subscript of a struct that declares
`__setitem__` but no `__getitem__` is `missingMethod` of its getter
(`missingGetter`), reported once the receiver is typed and before the
index, in `indicesOf` and in `typePlace` alike (#298). A place through
a subscript of a struct that declares `__getitem__`, or both, has no
type in the model, which types such a subscript only as a call (#198):
it keeps the index's error and the target's mutability
(`throughGetter`). An index of a list or an array that is neither a
place nor a literal is checked with its copies on, and its misfit comes
after its own errors (`resultCopyLast`).

## A literal as an index

Probed on the pin (`order/index_literal_*`, #335). The order depends on the
type of the place:

- **A list or a range.** The own errors of the literal's elements come
  first, their copies included: `xs[[True, nope]]` is `unknownVariable`, and
  `xs[[True, fm(m, 1)]]`, where `fm` takes `m` as `var`, `implicitCopy`. A
  list literal fits no overload of `__getitem__`, so the misfit comes next,
  before the copies that the literal itself would make
  (`rejected/index_literal_*`): `xs[[m]]`, `xs[[ms[0]]]` and `xs[[m, m2]]`
  are `noMatchingMethod`, and so is a nested literal.
- **An array.** The compiler builds the index first, as it would with no
  type expected, then asks whether a call in it may raise, and matches it
  last (`arrayOrder`). So `a[[m]]` is `implicitCopy` (#386), and `a[[True, 1]]`
  the `typeMismatch` of its elements, where a list gives `noMatchingMethod`.
  Where nothing may raise, `a[[True, rz(1)]]`, with `rz` a function that
  raises, is that `typeMismatch` too, `a[[rz(1), nope]]` is
  `unknownVariable`, and `a[[1, rz(1)]]` is `raisingCall`. A raising call in
  an array's index that is no literal waits in the same way.
- **A number.** The own errors come first here too.

An index that is a place has put the errors of its own indices in order
already, so the place around it reports the first of them as it is:
`xs[xs[[True, fm(m, 1)]]]` is `implicitCopy`. A place through a struct's
getter is still checked again without copies when its copy fails.

The model does not follow the order for a tuple, `t[[True, nope]]`, nor for a
number whose index holds a literal that copies, `n[[[m]]]`.

## Moving into part of the source

In an assignment `p = q^`, the implicit move constructor builds its
result in `p` and takes `q` mutably. When `p` lies inside an element of
a list held by `q`, the result aliases the argument. The checker uses
the same `invalidates` test as for a call that builds its result in
place, resolving references to their possible origins. The error is
`argumentExclusivity` on `q` (#158). Moving to the very same place, a
sibling field or an element of another list is allowed by this rule.
Calls such as `a.xs.append(a^)` and `put(a.xs, a^)` already check the
transfer beside the other arguments (#675).

The pin reports the conflict in the type phase, after typing the
target, checking mutability and matching the transferred value to the
destination. In `a.xs[i] = a^` an unknown `i` comes first. The conflict
precedes an uninitialized `i`, even an earlier uninitialized read or a
constant out-of-bounds index in another statement. Type errors in
different statements follow source order. The conflict is reported
even under `if False:` or after a return. See
`ownership/move_into_part_*`. The examples with a list of the enclosing
type declare a destructor, which the nightly 1.3.0.dev2026111905 needed
to reach the assignment
([D-0006](../conformance/decision-log-d0006.md), fixed since).

## A literal index in a compound assignment

For an `Int` named `n`, the pin reports `typeMismatch` on the outer
`True` of `n[[1, 2]][True] += 1`, just as on a read or on the
equivalent explicit self-assignment (#822). The literal fits an
`Int` index during typing. Its length fails SIMD's one-element
constraint only at instantiation. With an uninitialized `i` instead
of `True`, flow reports `uninitializedUse`. With `0` instead,
`noMatchingInit` appears only if the function is instantiated
(`order/index_822_*`).

The `order/index_822_*_move` cases combine this assignment with
`a.xs[0] = a^` (#158). The outer `True` and the move conflict are both
type errors, so the first of them wins. With an outer `0`, even a later
move conflict comes before the literal's length failure.
This also holds for a move through an alias and a literal in the
destination index (`order/index_822_move_*`). Moving a different
value into the list leaves the length failure visible.

An [undeclared call](conformance-classes-names.md#calls-of-undeclared-names)
in the outer index gives `unknownVariable`, as a read of the same name
does (#126). With `0` as the outer index, a later undeclared call
still takes precedence over the length failure. With `True` instead,
the assignment's `typeMismatch` wins (`order/index_822_call_*`).

## A call argument that holds the destination

A call that builds its result in `p` also conflicts with what it takes
by value: each `q^` passed to a `var` or `deinit` parameter, and a
receiver `q^` whose `self` is `var` or `deinit` (#1272). The same
`invalidates` test applies, so `cs[0] = take(cs^)` and
`h.cs[0] = h^.done()` are `argumentExclusivity` on `cs` and `h`. A
struct operator is a call of its method and follows the same rule. A
`^` that a borrowing parameter or `self` receives moves nothing, but the
call borrows the place, which is `argumentExclusivity` too (#1396):
`cs[0] = look(cs^)`.

Only the construction check counts these places. Argument lifetimes are
unchanged, and a by-value result keeps the error of the later use of
the moved value.
A list literal and list `+` are not calls in the model and are tracked
apart, in #1303 and #188. See `ownership/built_in_place_*`.

## Operands first

Inside a phase, an expression's own errors, of its callee, its arguments
and its indices, come before the error of the operation that uses it.
The verdict that an expression gives no reference, `notAReference`, is
such an operation's error: a `ref` binding, and a field, subscript or
method that needs a place, check the whole expression first (#1595,
[the feature's rule](../../tests/sweep/error-order/README.md#rule)).
A literal is built, its copies included, before the operator that takes it
looks for its method: `not [m]`, `-[m]`, `b and [m]` and `if [m]:` are the
`implicitCopy` of `m`, and `not [1]` the missing `__bool__` of an array
(`order/operand_literal_*`).
This one check replaced the special cases that let iterator and range
calls and getter results report their own errors first, and fixed the
24 `__NI` sweep programs and the examples of #887, #1135, #1524 and
#1544.
