# Operand order: status

The probes on which the model is behind the compiler, for the rule in
[README.md](README.md).

The model agrees on 1089 of the 1112 probes. It is behind on 23, listed under
the issue that each waits for:

- `ri_list_r`, `ri_dies_lit` and `ri_part_lit` (#1329): `f(g[D(1)])` with a `mut` parameter, where the getter of `g`
  returns a reference to its index, which may not change. The compiler copies the element into the temporary
  that the setter stores, so a list is `implicitCopy`; the model copies nothing.
- `t_again_elem_val`, `t_again_same_arg`, `t_again_same_read` and `t_again_three_places` (#1329): `n[I][J] = V` where
  what a getter in `I` reads is read by `V` or `J` too, where `I` is itself an element of an `Int`, or with three
  indices. What dies between the two runs of the getter dies earlier or later in the model.
- `t_in_14` and 15 programs of `t_tuple_*` (#1329): a tuple literal copies its elements where the literals are built, in
  their order, so `(i, k[i])` holds the `i` from before the getter of `k` changes it. A tuple that is the
  whole value of a `return`, of an assignment or of a `var` with a type reads them after the getters
  instead, as the model does for every tuple.

What a late getter does in its turn is modelled for every operation: its call before the copies when a
`ref` parameter takes its value, the moves in its index, its change of an index that an element of an `Int`
ignores, and `in`, which reads its right operand first.

## Folded issues

On 2026-12-17 these single-program issues were closed into this feature. Each `iNNNN` program is the issue's own example, recorded later with the rest.

- #308, Read the places of a literal nested in a literal operand late: `i308_1` to `i308_6`: its two examples recorded on the pin, where the first now runs and the second compares lists with `==`, as the literal no longer converts to an array of arrays and a list has no `>`, and four programs around them
- #1131, Destroy a value before a late getter that shares its literal with a direct read: `i1131`
- #1452, Read a place in a one-element literal in turn with late subscripts: `i1452`
- #1463, Reject a place that a late getter invalidates in calls and operators: `i1463_1` to `i1463_7`. The variant whose getter empties the list is left out, as it does not finish
- #1464, Keep a one-element literal apart from the place it reads: `i1464_1`, `i1464_2`
- #1532, Copy and move one place in the same literal: `i1532`
- #1533, Keep what a returned reference in a late getter's index points into: `i1533`
- #1539, Build a literal that a returned reference points into when the call reads its arguments: `i1539`
- #1541, Accept a move in the index of a subscript read late after a literal that reads the place: `i1541`
- #1550, Read what late getters refer to once all of them have run: `i1550`
- #1566, Read every index into an Int after the value of an assignment: `i1566_1`, `i1566_2`
- #1574, Destroy what a list index last uses when a call returns the index by reference: `i1574`
- #1576, Destroy the holder of an assigned element before the arguments when both are parameters: `i1576`, moved to the destruction feature (#1592)
- #1577, Call the getter of a late index twice when its struct has a setter: `i1577`
