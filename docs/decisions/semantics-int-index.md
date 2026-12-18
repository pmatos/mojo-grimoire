# Current decisions: semantics, an index of an `Int`

This page continues [semantics-lists.md](semantics-lists.md) with an
index of an `Int`, which reads its one element as an array's of length 1.

## An index of an `Int`

`Int` is `SIMD[DType.int, 1]`, whose `__getitem__` and `__setitem__` read
and write its one element. The human ruled on 2026-11-20 that indexing an
`Int` joins the subset (#127):

- `k[0]` is the `Int` `k` itself, read or assigned, also through a field,
  an element, a parameter, a reference, another index and `+=`. It is an
  element of `k` for initialization and for changes, as an array's is.
- Any other index is a compiler bug, since the nightly ignores the index
  ([D-0009](../conformance/decision-log.md), provisional): the model
  checks it as an array's of length 1. A constant index is rejected when
  it is negative (`negativeIndex`) or at least 1
  (`constantIndexOutOfBounds`), reported late as for an array; a computed
  one other than 0 fails at run time. A constant index is the literal
  expression's value wrapped to 64 bits, as it is when it becomes an
  `Int` (#433).
- An index must be an `Int`: `__getitem__` of an `Int` has one overload,
  so a `Bool` index is `typeMismatch`.
- The element has no memory origin: `ref r = k[0]` and a `return` of it
  are `escapingReference`, as the compiler reports "doesn't have a memory
  origin". A temporary a call makes of it, and a reference that call
  returns into it, are not, as below. `k[i] = v` is `k.__setitem__(i, v)`: it
  locates `k` and runs the calls in `i` before `v`, as a list's element is
  located before its value (#1396). The setter then takes its operands
  from the right, as a reflected operator does: the subscripts read late
  in `v` are called, and its places read, before those in `i` (#1582).
  So `v` may invalidate neither `k` nor a place `i` is read from, nor one
  that the index of an `Int` holding `k[i]` is read from, as in
  `k[r][0] = low(ys)`, though the model still evaluates such an inner
  index before the value, where the compiler reads `k[r]` as a late getter
  passed `mut` (Appendix A); `k[i] = zero(i)` stores at the `i` that `zero`
  leaves, and `k[z[i]] = i` stores the `i` that `z`'s getter leaves.
  The interpreter decides this from the place's static type, never from
  what its lists hold.
- As an operand of an operation, `k[i]` is a subscript read late, as a
  struct's with a setter is (#1582): an argument of a call, a method or
  a fieldwise initializer passed by value or `ref`, an argument of
  `print`, an operand of a binary operator other than `and` and `or`,
  and an element of a literal that does not stand. Its base is located
  and the calls in its index run in their turn, depth first; its getter
  reads the places in its index, calls the getters there and reads the
  element once every operand is evaluated, in operand order among the
  operation's other subscripts read late and literals. So
  `show(k[z[i]], bump(i))` runs `bump` before `z`'s getter, what the
  index last uses dies when the element is read, after the later
  operands' calls, and `show(k[xs[0]], grow(xs))`, where `grow` changes
  `xs`, is `invalidatedReference`, as the compiler reports it.
  Its index is an argument of its getter, so an element of an `Int` in it
  is read late too: `show(n[n[z[k]]], bump(k))` runs `bump` first. A
  literal of one `Int` on the left of an operator is built once a getter
  on the right has been called, as a literal is: `[r[k]] + n[z[k]]` calls
  `z`'s getter first, `r[k] + n[z[k]]` `r`'s.
  Elaboration marks such an element (`MojoGrimoire.Elab.markLate`); the
  interpreter reads a marked element late (`Operand.intElem`). Elsewhere
  the element is read where it stands: passed `mut` (below), under a
  unary operator or `and` and `or`, in the index of another place, as the
  target of an assignment or the value of a subscript assignment
  (`s[r[k]] = n[z[k]]` calls `z`'s getter before `r`'s), as the whole
  value of a statement and in a literal that stands.
- Passed `mut`, `k[0]` is a temporary the compiler writes back (#222).
  The call receives a copy of the element in a cell of its own, so
  argument exclusivity does not cover it, and once the call returns the
  cell is stored into the `Int` that the argument located, the last such
  argument first: `two(k[0], k)` and `two(k[0], k[0])` print `8`.
  `setk(k[0], k)` prints `5`, and `setk(k, k[0])` prints `100`: the
  temporary's value is written back over the `5` the call stored in `k`.
  A computed index is evaluated once, when the argument is prepared, and
  the write-back stores where the base was located then, whatever the
  index expression says later (`two(k[pr(0)], k[pr(0)])` prints `eval 0`
  twice, then `8`). The cell is the call's, as a temporary argument's
  is. Its indices are checked as any `Int` index: a constant out of range is
  `constantIndexOutOfBounds`, a negative one `negativeIndex`, and a
  computed index other than 0 fails at run time (D-0009).
- Passed `ref`, `k[0]` is an immutable temporary: `ref r = same(k[0])`
  binds `r` to the copy, so a later `k = 9` does not change `r`, which
  prints `7`. The binding is accepted although it points into a
  temporary; only returning such a reference is `escapingReference`. The
  reference may not be changed through, so `ref r = same(k[0]); r = 5` is
  `immutablePlace`, as is `ref r = pick(k[0], s); r = S(2)` when the
  temporary is one of several origins; the compiler reports "expression
  must be mutable in assignment" for both. A
  `ref` binding written directly on the element, `ref r = k[0]`, is still
  `escapingReference`, as the compiler reports it, because the element
  has no memory origin.
- A `mut` temporary holds a reference into its base, so a change of the
  base as a whole invalidates it: `wipe(xs, xs[0][0])`, where `wipe`
  assigns `xs`, is `invalidatedReference`, as the compiler reports it. A
  change of the element through the same call's other arguments does not
  invalidate it, since the write-back stores where the base was located.
- `k[0]` passed to a `read` parameter that the callee's origin names is a
  signature the compiler rejects. Passed `read` or owned otherwise,
  `k[0]` is copied, as the ruling allows.
- The slots that the indices into an `Int` of an assigned element read late
  live until the store (`lateIndexSlots`), so `k[w.n] = w.n + 1` and
  `k[w.n][0] = 1` destroy `w` after it, as the compiler does. An index may also be a call that returns a reference,
  such as `k[num(w)]`: the call runs before the value, and the reference is
  read after it. For a target of any type passed in registers, the
  order at the store does not depend on the declarations: what the value
  used dies first, then what the outermost late index reads, then what the
  store reads of the value, then what the other late indices read, from the
  outside in, then the variable that holds the target (`elabAssign`, #1538). A literal `[u.n]` is an operation, so what it
  reads is used by the value (`keptLiteral`). The fields of a `deinit`
  parameter follow the same order, with one turn before it for what the
  indices of the target read, except an index into an `Int`
  (`targetIndexReads`, `assignOps`). A field dies in the last turn that reads
  it, a part of it or the whole parameter (`lastRead`). Every operation has turns of its own (`opTurns`): what its
  operands' indices read, the operands taken by value, those taken by
  reference, and what a returned reference points into. A struct that is not passed in
  registers is copied by one call, so its source and the target share the last turn.
- `p op= e` evaluates the indices of `p` once
  ([references](semantics-references-calls.md), #1538), so `k[f()] += 1`
  runs `f` once. `p = p op e`, written out, evaluates them twice, as the
  compiler does. Into an element of an `Int`, and into a subscript of a
  struct with a getter and a setter whose element is an `Int`, the getter
  reads the element after the value, as a literal of one `Int` on the left
  of an operator is read, and the setter then loads and reads the index
  again (#1582): the calls in the index run once, its subscripts read late
  twice. So `k[g[0]] += 1`, where `g`'s struct has a setter, calls `g`'s
  getter twice (#1577), and `k[z[i]] += r[i]` calls `r`'s getter first.
  The operator is the `Int`'s own, as in `x op= e`: the value is typed on
  its own, so one whose type has only `__radd__` does not fit it. The
  calls in a struct's key of any type, such as a `String`, run once. A [literal's length](semantics-error-order-place.md#a-literal-index-in-a-compound-assignment)
  can fail only at instantiation (#822).
