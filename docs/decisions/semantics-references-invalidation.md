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
- A late getter, a subscript of a struct with `__getitem__` and
  `__setitem__`, whose getter takes a place `mut` changes it when it is
  called, whatever its body does (#1582, #1463). An operation locates
  every operand first; then, in operand order, from the right for a
  reflected operator, it calls such a getter when it loads its operands,
  or, when the getter is passed `mut`, when it reads them. The change
  invalidates a reference into an element of the list that is located
  first and still in use: a use ends when it is copied (a `var`
  parameter, a field taken by copy, an element of a literal operand, which
  is copied when the literal is built from its elements in their order),
  when it is read for a value passed
  `read` by value (an `Int` or a register-passable struct), and otherwise
  when the operation is done. So `two(m[xs], xs[0])` and
  `eatv(m[xs], xs[0])` are `invalidatedReference`, while
  `eatv(xs[0], m[xs])` runs. This holds for calls, methods,
  constructions, function values, `print`, `String(a, b)`, `len`,
  operators, comparisons and `s[I] op= V` through a setter, but not
  `s[I] = V`. A nested call runs before, in text order; an argument,
  a getter or a literal, that another getter takes `ref` as its index is
  evaluated in its turn, with its getters, which make their changes then,
  as a nested call does: a reference located before it, or bound with
  `ref` before the operation and used after it, is invalidated
  (`two(ys[0], mr[[m[ys]]])` and, after `ref r = ys[0]`,
  `two(mr[[m[ys]]], r)` are rejected; `two(mr[[m[ys]]], ys[0])` runs).
  Such a literal is built in its turn, in a literal's steps, and what it
  reads is no reference of the operation then (`two(m[ys], mi[[ys[0]]])`
  runs, `two(m[xs], mi[xs[0]])` is rejected), and a call that returns a
  reference stays one, as a place does (`two(m[ys], mi[idr(ys[0])])` is
  rejected). A getter so taken runs before a later operand's getters
  (`two(mi[g[ys[0]]], f(m[ys]))` calls `g`'s getter, then `m`'s, then
  `mi`'s), and is a value of its own, which a setter that takes the index
  `mut` cannot change (`mx[m[ys]] = 1` and `inca(mx[mip[k]], 2)` are
  `immutablePlace`), but one that returns a reference stays a reference,
  as a place does (`two(g[h[0]], eat(h^))` is `uninitializedUse`, where
  `h`'s getter returns a reference into `h`). Whether an
  argument is so taken, and as a place, a built value, a reference or any
  other value,
  is one classification (`Check.argTurn`) that the checker, the
  elaboration and the interpreter all read. The setter that `s[I] = V` calls builds its index so too,
  before the value, when its getter takes the index `ref`, whatever the
  setter takes (`mr[[m[ys]]] = ys[1]` and `mlb[[m[ys]]] = ys[1]` run, where
  only `mlb`'s getter takes it `ref`; `ma2[[ys[0]]] = m[ys]`, where only
  `ma2`'s setter does, and `mr.__setitem__([m[ys]], ys[1])` are
  rejected), and so does a late getter as its index (`ma1[m[ys]] = ys[0]`
  runs, where `ma1`'s getter takes the index `ref`). A literal that a late
  getter takes by value or `var` is built when the getter is called, and
  reads its elements then: a late getter called before invalidates them
  (`two(m[ys], mrr[[ys[0]]])` is rejected, and so is
  `two(mrr[[ys[0]]], f(m[ys]))`, whose nested call runs first). The index
  of a getter passed `mut` and stored back is read again once the
  operation is done, after the getter that takes it changes its places
  (`print(gm[mip[gm.l[0]]])` is rejected, where `gm`'s getter takes
  `self` and its index `mut`), and so is the index of an element of an
  `Int` passed `mut`, read again when the element is stored back
  (`inca(k[gl[gl.l[0]]], 1)` is rejected, where `gl`'s getter takes
  `self` `mut`). A
  literal taken as an `Int`, as `range` takes one, is built as a call of
  its elements: it calls its getters, then reads its elements. The getter
  in the index of an element of an `Int` read late is called when the
  element is loaded. The model checks these steps once per operation
  (`Check.Steps`) and makes the changes deferred since the operation
  started when it is done (`Check.Operation`), so none outlives a
  statement. A literal with no type expected that initializes a value
  is such an operation of its elements, built from them in their order:
  `var l = [xs[0], m[xs]]` and `var l = [mi[xs[0]], m[xs]]` run, while
  `var l = [m[xs], xs[0]]` and `var l = [m[xs], mi[xs[0]]]` are
  rejected. In any literal, a getter that returns a reference is called
  in its turn, but its reference is read once the innermost literal that
  holds it is built: `[gi[xs[0]], m[xs]]` and `[[gi[xs[0]], m[xs]]]` are
  rejected, where `gi`'s getter returns a reference to its index, while
  `[[gi[xs[0]]], [m[xs]]]` runs.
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
the corresponding plan and its equality in the same PR. The compiler
simplifications are `checkExprAs_eq_prepared` and
`Quick.elabExpr_eq_indexed`. The latter uses `elabExpr_eq_prepared`
for expressions that stay on the ordinary plan.

`MojoGrimoireTest.Elab.Scaling` measures each pass for chains of calls
through one origin, on their own, as operands of a sum and in an
assignment. The plans descend through ordinary function calls and unary
and binary operators. Other forms, such as a method or a list literal,
retain their ordinary walks.

Three shapes of #305 make a list longer at each level: a `pick` chain
through distinct variables, `same(…) + v_i` with a variable for each level,
and `same(…) + P(1)` with a temporary for each. The checker asks of the
places of an argument only what can have changed, by theorems that also are
compiler simplifications:

- `Check.recheckArgs_eq_quick`: an argument whose places are parts of whole
  variables passes its second check when no change was recorded since its
  first. One table of the variables settles all its places.
- `Check.exprTyAt_eq_quickExprTyAt`: the type of what a call gives needs the
  origins of its arguments only when it holds a pointer.
- `Check.union_eq_quickUnion`: a list joined with an empty one is itself.

For a chain such as `pick(pick(a, b, True), c, True)`, each call adds
a possible place. The prepared check now shares these places as difference
lists (`Check.Probe.Batch`). Passing on a whole parameter joins two
batches without walking either. Each batch records whether it is empty
(`Batch.empty_iff`). A join with an empty batch returns the other batch
directly. Thus a chain through one place keeps a single emitter even when
a mutable argument forces that place at every call. Projecting a field or
several parts still uses `namedParts`. A read by value uses a separate
batch of places as written, before resolving aliases (`written_eq`).
Both preserve order and duplicates. The tree shares a table of the
innermost bindings for its origin probes, callee names and checks of
whole variables passed to `ref` and `read` parameters (`readBinding_eq`,
`checkLeaf_eq`). The latter keep their argument conversion, literal
restriction and late read. A flat call uses direct searches unless its
declaration supplies the table.

Consecutive declarations in a straight-line block share a table for
duplicate names and initializer calls (`Probe.straight_eq`). The
instantiation walk does the same for declarations of the enclosing
body (`instBlock_eq_indexed`). If the full list of variables is unchanged,
`Locals.enter` reuses the table. This happens after a typed discard
or when instantiation skips a hidden temporary declaration. A new
binding enters the table when the next statement sees it. If an
earlier binding changed, for example because an initializer moved a
value, the table is rebuilt from the current variables. Other
statements end the run.

- `stillWhole_valid` and `recheck_eq` let each argument carry one bit
  saying that all its places belong to whole variables. The bit suffices
  only in the same scope and with no intervening change. Otherwise the
  ordinary check runs on the full places. Literal reads still run.
- `conflicts_eq` checks shared origins first. If there are none, it skips
  building shapes when the locations are all immutable and cannot give
  a view error. A pointer parameter, mutable location or unsupported
  argument keeps the full check in its original order.
- `invoke_eq`, `finishBatch_eq` and `checkExprAs_eq_prepared` tie these
  actions to the ordinary call and expression rules on every input.

`MojoGrimoireTest.Check.NestedOrigins` measures all three shapes and a
chain through one place beside a mutable argument in either position.
`MojoGrimoireTest.Check.CallCompletion` checks both empty branches of
`Batch.join` directly and isolates a growing choice with the nested call
in either argument. `MojoGrimoireTest.Check.LocalReads` doubles runs of
declarations with flat calls, alone and followed by a sum through each
variable, in both walks. It also doubles the number of named variables
and the run of typed discards that follows them. At instantiation it
does the same with the hidden declarations of a nested sum.
Heartbeats miss searches that allocate nothing,
so a separate test pins the indexed action for a `read` argument.
The cost of updating variables at their destruction is separate.
See #305 and #971 for the costs of these programs across the passes.

The ordinary expression rules look for last uses among the operands
(`opDrops_eq_found`, #305, #971). For each slot they use, the search checks
whether it is live afterwards. If none dies, it returns the live list
unchanged and skips the owned list. When a slot dies, the search still
scans owned slots for its assigned parts and, for deaths after the
operation, for destruction order. Preparing operands can also filter the
owned list in `locOperand`, `directOf` and `CallPlan.cons`.
`MojoGrimoireTest.Elab.OperandDeaths` measures one operation.

For a chain through the first operand, `Elab.Quick.Expression` shares
an owned index, a table of the variables in scope and a live index
across calls, operators and temporary bindings (#305, #971). Each new
group of slots adds only occurrences absent from earlier groups,
preserving repetitions within the group. A reference argument keeps
all its origins live. When the result names that parameter and borrows
the argument, the next operation can skip that entire group
(`Quick.Trim.drops`). A by-value load retains only owned slots, so
the first borrow inside it still checks the full group. Copy ordering
selects the owned occurrences at their last load. Uses and temporary
bindings are collected in order, and drops concatenate without copying
the inner releases at every level. An empty contribution leaves the
other sequence unchanged, so reading a fixed live list at every field
operand takes constant work per read. Before a left operand runs, the
plan collects the uses to its right. It passes those uses on as a
single group, preserving the occurrences in the first contributing
group for each slot. This bounds the work for repeated reads of the
same slots on the right. A growing set of distinct slots on the right
can still require a growing traversal.

At the top of a declaration, `Quick.temporaryDrops` collects the hidden
variables once if any local releases need testing. It searches that
list for a single candidate and indexes it for several candidates.
`Quick.operationDrops_value` preserves the full operation, including
the order of releases and which ones wait for the statement.

`MojoGrimoireTest.Elab.IndexedExpression` doubles the depth of all
three expressions after the temporary bindings are named. It counts
index construction, operand searches and ordered results and measures
allocations through `elabExpr`. It also runs both sums at the top of a
declaration, counting the temporary walk, and exercises fixed live
slots and empty or repeated uses on the right. These checks cover
expressions. They do not measure the enclosing block or the ordinary walks retained for
late reads, short-circuiting operators and other evaluation orders.
`Quick.indexed_value` allows a statement to supply the indexes directly.

The enclosing statement also shares the ordered uses (#305).
A declaration adds pointees to the uses returned by its initializer
(`elabExpr_uses`). A print takes its uses from all the original arguments,
including the pointees passed by each one, even when a nested operation
needs the full continuation. Entry liveness and destruction use the same
list (`BlockPlan.straight_eq`). `Quick.statement_value` preserves the
different rules for locating a place, binding a reference and discarding
a value.

A move rules out the exact slot. Destruction inside the statement
also rules out parts below a released slot. Index the released places
once for both queries, separately from moves. This distinguishes even
two places that have the same field path. Only then add the new values
and exclude slots live afterwards (`Quick.surviving_value`,
`Quick.dying_eq_deathsAt`, `BlockPlan.ending_eq`).

`IndexedExpression` also runs the print of the choice and the two
declarations with a following use of the result. It counts the indexed
work of each statement including reading the live layer, and compares
growth with just the old search through the inner releases. The
expression counts above cover evaluation separately. These measurements
exclude the cost of constructing the scope and the ordinary walks for
moves, consuming methods and collecting releases from printed arguments.
