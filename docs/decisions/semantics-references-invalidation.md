# Current decisions: semantics, references invalidated by a change

This page continues [semantics-references.md](semantics-references.md)
with the changes that invalidate a reference into an element of a list.
It was split from that page to keep it within the file-size budget.

## References invalidated by a change

- A reference into an element of a list is invalidated when the list, or a
  place that holds it, changes as a whole. That means it is assigned, or
  passed `mut`, which includes `append` and `pop`. A `ref` parameter
  promises read-only access, so passing a place to one changes nothing
  (#314, #1395): `var n = g(w)` leaves a reference into an element of `w`
  valid when `g` takes `w` `ref`, whatever `f` holds `w` by. A `mut`
  temporary of the
  element of an `Int`, `k[0]` passed `mut`, holds a reference into its
  base, so a change of the base as a whole does invalidate it (#222):
  `wipe(xs, xs[0][0])`, where `wipe` assigns `xs`, is
  `invalidatedReference`, as the compiler reports it. Passing the element
  itself `mut` through the same call does not, since the write-back
  stores where the base was located. Using the reference
  afterwards, on any path
  or on a later iteration of a loop, is rejected (`invalidatedReference`),
  as the compiler does (#55). Changing one element, reading the list,
  or assigning a whole array does not invalidate it, since an array holds
  its elements in place. Any other change to an origin while a reference
  to it is live is not rejected.
- An assignment `p = e` locates its destination before it evaluates the
  value, and a value that changes the list holding `p` invalidates the
  destination (#1396): `xs[0] = bump(xs)`, where `bump` appends to `xs`,
  and `xs[0] = xs.pop() + 1` are `invalidatedReference`, "use of
  invalidated interior reference", as the nightly 1.4.0.dev2026121305
  reports them. This retired D-0002, as the human ruled on 2026-12-14
  (#1393).
- A subscript changes nothing (#282, #1395): an array's `__getitem__`
  takes `self` by `ref`. With `v: Array[List[Int], 1]`,
  `print(v[0][0], v[0])` prints `1 [1]`, and `ref r = v[0][0]` stays valid
  across later subscripts of `v`, in any function, whatever it holds `v`
  by.

## Nested calls

For a fixed program, each call's origins can be determined from those
of its arguments. A change to the variables in scope or to strictness
causes a fresh lookup. Each change to a place adds
its shape to the front of a history with a stored length. A mark selects
the same changes in the same order as in chronological storage
(`ChangeLog.drop_eq`, `refs/origin_plan_*`). The slots that the argument
keeps alive can likewise be found before determining their last uses.

`Check.CallPlan` and `Elab.CallPlan` prove their prepared computations
equal to the original rules on every input. When changing argument
checking, operand order, origins or drops in the original rules, update
the corresponding plan and its equality in the same PR. The equalities
are compiler simplifications for `checkExprAs` and `elabExpr`.

`MojoGrimoireTest.Elab.Scaling` measures each pass for chains of calls
through one origin, on their own, as operands of a sum and in an
assignment. The plans descend through ordinary function calls and unary
and binary operators. Other forms, such as a method or a list literal,
retain their ordinary walks. The separate cases in the discussion of
#305 where the number of origins or live slots grows with the depth
remain to be optimized. A `pick` chain adding a distinct variable at
each call enlarges the lists of possible places. Temporary arguments can
also enlarge the lists that `opDrops`, `diff` and `union` visit.
