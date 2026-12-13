# Current decisions: semantics, references invalidated by a change

This page continues [semantics-references.md](semantics-references.md)
with the changes that invalidate a reference into an element of a list.
It was split from that page to keep it within the file-size budget.

## References invalidated by a change

- A reference into an element of a list is invalidated when the list, or a
  place that holds it, changes as a whole. That means it is assigned,
  passed `mut`, which includes `append` and `pop`, or passed `ref` from a
  place that may be changed and is not reached through `p^`. A `ref`
  parameter counts as one that may be changed, since the compiler does not
  know its mutability where it is passed on, and so does a `ref` binding
  to one or a place reached through them (#314): `var n = g(w)` invalidates
  a reference into an element of `w` when `f` takes `w` `ref` and `g` takes
  it `ref`, and also when only a `ref` binding to `w` is passed. A
  by-value `read` parameter, the whole list's own reference, an array, an
  `Int` and a place reached through `p^` do not. A `mut` temporary of the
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
  its elements in place, but a subscript of an array that holds the list
  does, as the next bullet says. Any other change to an origin while a
  reference to it is live is not rejected.
- A subscript of an array that may change, `v[i]`, changes the array too,
  for the references into an element of a list inside it (#282): the
  compiler passes the array to `__getitem__` as a mutable `self`, and
  rejects a later use of such a reference as "use of invalidated interior
  reference" (`invalidatedReference`). With `v: Array[List[Int], 1]`,
  `print(v[0][0], v[0])`, `two(v[0][0], v[0])` and `ref r = v[0][0]`
  followed by `print(len(v[0]))` and `print(r)` are rejected. So is
  `u[0][0].append(u[0][0][0])`, whose receiver is located first. An array
  may change when it is a local variable, a `var`, `mut` or `ref`
  parameter or `self`, or a reference into one that may change. A `ref`
  parameter counts, since the compiler does not know its mutability, and
  so does `ref e = v` with `v` one. A reference that a call returns
  through a `read` parameter does not. A `read` parameter, a
  place reached through `p^` and a subscript of a list do not:
  `print(v[0][0], v[0])` runs in a function that takes `v` `read`, and so
  does `print(z[0][0][0], z[0])` with `z` a list of such arrays. Reading
  the array whole, `print(v[0][0], v)`, does not invalidate either. Neither
  does a subscript after an operand that is read at once,
  `print(v[0][0] + 1, v[0])`. A reference to the array's element itself,
  `ref e = v[0]`, stays valid. A store through a reference that an earlier
  statement invalidated so is rejected. When the store's own value
  invalidates it, as in `r = v[0][0] + 1`, the compiler locates `r` before
  the value and accepts the store, and so does the model. Only a later
  read of `r` is rejected. An assignment locates its target before it
  checks its value, so a subscript of an array in the target invalidates a
  reference that the value reads: `ref r = v[0][0]` followed by
  `v[0][0] = r`, `v[0][0] = r + 1`, `v[1][0] = r` with
  `Array[List[Int], 2]` or `v[0] = [r]` is `invalidatedReference`. A value
  that is itself a place in the target's array is located after the
  target, so `v[1][0] = v[0][0]` runs, and a list's subscript or an array
  that holds no list invalidates nothing, so `w[0] = r` and `a[0] = r`
  with `a: Array[Int, 1]` run too.

## Nested calls

For a fixed program, each call's origins can be determined from those
of its arguments. The ordinary and possible permissions to change a place
can differ, so each has a separate answer. A change to the variables in
scope or to strictness causes a fresh lookup. Each change to a place adds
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
