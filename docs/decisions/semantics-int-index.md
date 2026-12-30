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
  one other than 0 fails at run time. A constant index is a
  number that is written (`writtenSum?`), wrapped to 64 bits as it is when
  it becomes an `Int` (#433): `Int(7) & 6` is constant, and `Int(9) % 5`
  is not (`tests/sweep/mlir-edges/wi_*`).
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
  So `v` may invalidate neither `k` nor a place `i` is read from;
  `k[i] = zero(i)` stores at the `i` that `zero` leaves, and
  `k[z[i]] = i` stores the `i` that `z`'s getter leaves. Into an element
  of an `Int` that is itself an element of an `Int`, `k[r][0] = v`, the
  store goes through the temporary of `k[r]` passed `mut` (below): read
  once `v` and `0` are, then stored back after `r` is read again, so
  `n[z[k]][0] = bump(k)` calls `z`'s getter after `bump`, then again.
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
  the element is read where it stands: under a
  unary operator or `and` and `or`, in the index of another place, as the
  target of an assignment or the value of a subscript assignment
  (`s[r[k]] = n[z[k]]` calls `z`'s getter before `r`'s), as the whole
  value of a statement and in a literal that stands.
- Passed `mut`, `k[0]` is a temporary the compiler writes back (#222),
  read late, as a subscript of a struct with a setter passed `mut` is
  (#1582): it takes its turn with the plain places, once the later
  operands' subscripts read late are called, and once the call is done
  its index is loaded and read again, its getters called again, to store
  it back. So `two(n[z[k]], bump(k))` runs `bump`, then `z`'s getter
  twice. The call receives a copy of the element in a cell of its own, so
  argument exclusivity does not cover it, and once the call returns the
  cell is stored into the `Int` that the argument located, the last such
  argument first: `two(k[0], k)` and `two(k[0], k[0])` print `8`.
  `setk(k[0], k)` prints `5`, and `setk(k, k[0])` prints `100`: the
  temporary's value is written back over the `5` the call stored in `k`.
  The calls in the index run once, as the arguments are evaluated, and
  the write-back stores where the base was located then
  (`two(k[pr(0)], k[pr(0)])` prints `eval 0` twice, then `8`). The cell is the call's, as a temporary argument's
  is. Its indices are checked as any `Int` index: a constant out of range is
  `constantIndexOutOfBounds`, a negative one `negativeIndex`, and a
  computed index other than 0 fails at run time (D-0009).
  The write-back is an operation of its own after the call: the callee's
  parameters, the call's temporaries and what the call last used die
  first, then each write-back runs, the last argument first, reading the
  index again, whose getters destroy what they last use once their
  arguments are read, and then the temporaries of the index die. What the
  index reads lives until then, `bump2(n[t.n], t.n + 1)` included. A base
  that is itself such an element, `inc(n[z[1]][z[2]], 5)`, is read into
  its own temporary, which the element's write-back stores into and then
  writes back in its turn, reading its own index again, so what the
  getters of its index read lives too when they have a setter:
  `inc(n[a[0]][b[0]], a)` calls `a`'s getter again after `inc`. Any
  other call in the index runs once, and what it reads may die before
  the call: in `eat(n[v[k.n]], k^)`, where `V` has no setter, `k` moves. Since the write-back reads them,
  another argument is not the last use of the places in the index: `eat(n[u.n], u)` copies `u` for a `var`
  parameter, `eat(n[u.n], u^)` is `uninitializedUse`, and in
  `inc(u[d.v], d)` `d` dies in the write-back, after the call's own drops
  and before the setter. A method, a construction and a function value
  write back as a function does. When the callee raises, nothing is
  written back, and the temporaries die in reverse order of creation: the
  arguments' temporaries, the last first, then those of their indices,
  the last first; a setter that raises destroys its own temporary and
  index first. A struct subscript passed `mut` whose receiver may not
  change is `immutablePlace` only when its setter is called, once the
  whole call matches: a type misfit of it or of a later argument comes
  first (`recheckBack`). So is one whose setter takes `mut` an index that
  is no place that may change, nor a reference into one (#1582):
  `bump(g[d])`, where `d` is a `read` parameter, `bump(g[h[0]])`, where
  `h` is one and its getter returns a reference into it, and
  `bump(g[5])`; `bump(g[e])` runs when `e` is a `var`. An index that
  the getter takes by value and that is itself such a subscript, which
  gives no reference into its receiver, is stored back by its own
  setter: `bump(g[gr[k]])` runs with a `read` `k` when the setter of `gr`
  takes `k` `ref`, and is rejected when `gr` may not change or when the
  setter of `gr` takes `k` `mut`. When the getter of `gr` returns a
  reference into its index, that reference is the index when it may be
  changed through: `bump(g[gr[k]])` runs with a `var` `k` even when `gr`
  may not change, but an index that `g[h[gr[f(k)]]] += 1` saves by value,
  `f(k)`, is a temporary. A method's `mut`
  argument is checked so too, once the call is done (`w.m(g[d])`).
- A struct subscript passed `mut`, not taken in its turn, whose getter
  returns a reference that may not be changed through, such as one into a
  temporary index, is stored back by its setter too: `bump(gr[[k]])`,
  `bump(gr[3])` and `g[gr[[k]]] = 5` run, where the getter of `g` takes
  its index by value, and are `immutablePlace` when `gr` may not change.
  Taken in its turn, by a getter that takes it `ref`, it stays a
  reference: `ri[gr[[k]]] = 5` is `immutablePlace` when the setter of
  `ri` takes that index `mut` (#1582).
- A method of the element that a getter gives, `u[0].bump()`, is a call
  with the getter's result as its receiver: a `mut self` is stored back
  by the setter, or is the reference that a getter with no setter
  returns, and is `immutablePlace` otherwise (`TyEnv.elementCall`).
  Overload resolution takes a subscript whose setter stores it back as a
  place (`TyEnv.setterSubscript`): `g(s[0], "a")` fits `g(mut x: Int, y:
  String)`, and `h(s[0])` picks `h(x: Int)` over `h(var x: Int)`; with no
  setter it is a value, and that call is ambiguous (#1582).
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
  The write-back reads the index again, so another argument that takes
  `mut` a list the index reads invalidates it: `rlm(xs, n[xs[0]])` and
  `rlm(xs, u[xs[0]])`, where `u`'s struct has a setter, are
  `invalidatedReference` (`storedBack`).
- `k[0]` passed to a `read` parameter that the callee's origin names is a
  signature the compiler rejects. Passed `read` or owned otherwise,
  `k[0]` is copied, as the ruling allows.
- The slots that the indices into an `Int` of an assigned element read late
  live until the store (`lateIndexSlots`), so `k[w.n] = w.n + 1` and
  `k[w.n][0] = 1` destroy `w` after it, as the compiler does. A getter
  read late in such an index destroys what it last uses itself, once its
  arguments are read and before it is called: `n[t[d.v]] = p(1)` destroys
  `d` after `p` and before `t`'s getter, and `n[t[d.v]] += p(1)` between
  the getter's two calls, unless the store reads it of the value,
  `n[t[d.v]] = d.v`. Into an element of an element of an `Int` this is
  not yet modelled (#1582): `n[t[d.v]][0] = 3` destroys `d` between the
  getter's two calls, but the model keeps what the late indices read
  until the store. An index may also be a call that returns a reference,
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
  twice. Into a subscript of a struct whose getter gives a `String` or a
  struct, the element's in-place operator changes the getter's result, a
  temporary that the setter stores back. A getter that returns a reference
  through a `mut` or `ref` `self` gives the element itself: the operator
  changes it in place and no setter runs, and passed `mut` such a
  subscript is that reference. A struct element must declare the
  operator (`missingMethod`). With no setter, the getter's reference is a
  place, located before the value: `g[bump(k)] = bump(k)` calls the getter
  between the two calls of `bump`. An element of an `Int` that a struct's
  getter gives, `s[i][0] += v`, is not yet modelled (#1582). So `k[g[0]] += 1`, where `g`'s struct has a setter, calls `g`'s
  getter twice (#1577), and `k[z[i]] += r[i]` calls `r`'s getter first.
  The operator is the `Int`'s own, as in `x op= e`: the value is typed on
  its own, so one whose type has only `__radd__` does not fit it. The
  calls in a struct's key of any type, such as a `String`, run once. A [literal's length](semantics-error-order-place.md#a-literal-index-in-a-compound-assignment)
  can fail only at instantiation (#822).
