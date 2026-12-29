# Current decisions: elaboration

This page continues [semantics-interpreter.md](semantics-interpreter.md)
with the choices for elaboration, which makes destruction explicit. The
[interpreter](semantics-interpreter.md#the-interpreter) follows.

## ASAP elaboration

Elaboration, `MojoGrimoire.Elab`, makes Mojo's destruction points explicit.
Erasing the inserted drops and temporary bindings recovers the original
program up to the same erasure (`stripProgram_elabProgram`). A `drop`
requires a value. On a branch or loop edge where the slot may be empty,
`dropIfPresent` first checks whether that path left a value to destroy
(#31). The interpreter also destroys what a function still owns at return.
The compiler's recorded results pin the observable order (#25).

Rechecking the elaboration also checks the hidden cells that keep temporary
reference origins alive (#38). Filling one requires empty owned storage of
the value's type. A cleanup inside an expression releases it. For `and`
and `or`, the checker accounts for the path that skips the right operand,
where its temporaries were never filled.

- An assignment to an element of a list or an array of a value that a
  call, a method call, an initializer or a copy builds in place destroys
  the old element once the operation's operands are read, before it runs,
  the last of what dies then: the operation gets the element last among
  the places it destroys once its operands are read (#309). That is so
  unless it reads by reference a place that is not apart from the
  element, such as another element of the same list or the list itself;
  then the old element dies when the new value is stored, as it does for a
  transfer, a list literal and a call that returns a reference
  (`buildInPlace`'s rule, `MojoGrimoire.Elab.InPlace`). A call that
  builds the element in place and borrows the list it is in is rejected
  (`argumentExclusivity`, #1396), as the nightly 1.4.0.dev2026121305
  rejects it, which retired D-0019 and #685.
- A value dies right after its last use, which may be inside a statement:
  right after a nested operation reads it, when the operation takes it by
  value (a `var` argument, an `Int` or `Bool` passed `read`, an operator's
  operand), and right after the operation is done when it takes it by
  reference. The core calculus marks these points with `withDrops`. A
  value last used by the statement itself, by `print` or by the operation
  at the top of the statement, dies right after the statement, since the
  compiler destroys a discarded result first; a parameter last used by
  the operation at the top dies once the operation is done, as one nested
  deeper does (#407), unless a reference that the operation returns may
  point into it. Then the statement reads that reference, and the
  parameter dies after the statement's other values, and so does a local
  variable the reference may point into (#422). A value never used dies
  right after its definition. An assignment evaluates the indices of its
  place before the value, so a value whose last use is one of those indices
  dies there, before the value, while one whose last use is the value dies
  with the value (#306). A bare place read as an index counts that read as
  its use: `p.xs[d.k] = f(7)` destroys `d` before `f(7)` runs
  (`assign_index_drop_fieldread`), and a place reached through a field of
  the index place with it (`assign_index_drop_nested_fieldread`). A `ref` binding is not a use of the place it
  binds: a binding that no later statement uses leaves the place to die at
  its previous last use, as the compiler does (#523). An expression
  statement that is a place is no use of a bare variable or a field of one,
  so a value whose only later appearance is such a statement dies at its
  previous last use; an element, or a place reached through `p^`, is read
  by the subscript or the transfer that locates it and is a use, and so is
  a bare `p^`, which moves nothing (#400). A place reached
  through an element of a list or an array is read by the subscript that
  locates it, and a place reached through `p^.f` reads `p`, so the value
  the place starts from dies after the binding, and so does a temporary
  that the binding's expression made. A use of the reference, if
  there is one, keeps the place alive to that use. A use of a part of a
  reference bound to a place with no subscript on the way, `r.a` after
  `ref r = w`, is a use of that part of the place alone: a field never
  used through it, and an assigned part replaced before any use through
  it, die at their own last use, as the compiler does (#917). A value moved away with
  `^` is not destroyed there, nor one that `p^.m(…)` gives to a method
  that takes `var self`.
- When `and` or `or` skips its right operand, a local value that the
  operand would have consumed dies as soon as the left operand decides
  the result (#93). This holds for a transferred argument in
  `pick(False) and check(a^)` and a receiver passed to `var self` in
  `pick(True) or a^.take()`. In an `if`, the value dies before the
  selected branch runs.
- The index expressions of a place are evaluated before the place is
  located, and a value whose last use is in one dies there, before the
  place is read or assigned: the index is elaborated like the operation at
  the top of a statement, and a temporary origin argument in it is named
  and dies when the index is read (#377, #306).
- `_ = e`, also written `var _ = e`, evaluates `e` and discards its value
  (#250, #399). The compiler destroys that value after what the operation
  at the top of `e` last uses, so that operation destroys those values
  itself, as a nested one does, and the discarded value dies after them. A
  place, `p^` included, and a call that returns a reference are only
  located: nothing is copied, moved or destroyed but what dies there.
  `_: T = e`, also written `var _: T = e`, is elaborated and run as
  `_ = e` (#401), except that a literal is built as in a declaration
  (#1397).
- A branch of an `if` that does not use a value the other branch uses
  destroys it first. A value a loop uses dies after the loop. A value
  that a `while` body assigns and only the loop test reads dies once,
  after the test's last read of it; the pin destroys it twice, a compiler
  bug (#398, [D-0015](../conformance/decision-log-d0015.md), provisional).
- A `break` goes on with the values live after its loop, and a
  `continue` with those live at the loop's next test, so a value that
  neither uses dies before it, at its last use or at the start of the
  branch that holds it, as the pin does (#276). A body's liveness summaries
  take the slots live at both destinations as well as those live after
  each statement. Every loop supplies its own destinations, including on
  the second pass that keeps assigned parts live. The summary of a
  nested loop is shared across both passes (#990). With no assigned
  parts the second pass has the same head and can be omitted. An `if`
  without exits shares its continuation, and two branches that only add
  slots with no assigned parts can share the longer summary. This avoids
  repeated walks of nested loop bodies. The work of handling a growing
  number of distinct live slots still depends on the sizes of those lists.
  Theorem `MojoGrimoire.Elab.elabBody_live` gives equality of the complete
  explicit body, including the order of destruction.
- A `var` parameter that the body never uses dies before the body runs.
- An `out` result holds no value on entry, so nothing destroys it before
  the body. The values and parts that die there still do, in their order:
  in `def fill(mut x: W, out r: C)`, a body that starts `x.a.n = C(2)`
  destroys the old `x.a.n` first and nothing else (#1193).
- A `mut` parameter, `self` in a `mut self` method among them, is the
  caller's: the function never destroys its value, which lives at every
  `return` and at the end of the body, unless an assignment replaces the
  whole of it. Its old value then dies at its last use, as a local
  variable's does: inside the assigned expression, right after an earlier
  statement, at the start of a branch or of a loop's body, or before the
  body runs when the body assigns it before reading it (#251). A
  `return` of a call whose reference may point into it does not destroy
  it.
- A field's replaced value dies at its last use, as a whole variable's
  does (#396): `var h = Holder(Res(1, True), 5); print("go", h.r.go);
  print("mid"); h.r = Res(10, False)` prints `go True`, `drop 1`, `mid`.
  So does the value of a field in a branch or a loop body, of a `var`, a
  `mut` or a `mut self` parameter, and of a field whose old value is moved
  out before the assignment. On a path that does not replace the field
  before its variable dies, the old value stays in the variable and dies
  with it: after `if go: w.a = C(10)`, the else path destroys `w.a` with
  `w`, and the `if` path at the start of its branch. A replaced field of
  a parameter that the body replaces before any use dies before the body
  runs. A field's first value, assigned where the
  field held nothing, as in a struct built field by field, dies with its
  variable instead, unless a later assignment replaces it. This includes
  a field filled on just one arm of an `if` (#775). In an initializer
  or after a move from a local, the filled arm destroys the old value
  at its last use. The empty arm has nothing to destroy. An arm that
  returns contributes no fields to a later replacement
  (`ownership/assign_fill_*`). A list element
  is no such field: the element an assignment replaces dies when the new
  value is stored. When a loop body uses a variable only through one
  field, which it assigns before reading, and the variable is not used
  after the loop, each replaced value still dies once, as above, and the
  rest of the variable where the loop is left; the pin also destroys the
  whole variable after each iteration, a compiler bug (#776,
  [D-0018](../conformance/decision-log-d0018.md), provisional).
  A place on a line of its own, `w.a` or `w.a^`, uses and moves nothing,
  so it leaves the field's value where it is (#719). When a reference
  that a statement's call returns keeps the variable alive past the
  statement's other values (#422), a field of it that dies there dies
  with the variable, not before it.
- `LaterWrites` finds later replacements from each block's end
  (#1004, #971). Reference bindings leave summaries open. Queries keep
  distinct proper parts in a hash set after the first, omitting
  inherited writes on fallthrough. A masked hit therefore answers
  false without asking the enclosing block again. Branches index
  only the prefix needed and pass on distinct writes.
  Leading branches and loops defer summaries, including path searches
  for cases and `while True` (`PathWork`). Theorem `elabBlockTree_eq_pass`
  preserves the ordered live slots, statements and full list of writes.
- Only operand slots can die at an operation (`opDrops_eq_found`, #971).
- An `out` result starts empty. Before running the body, skip its drop
  even if other parameters or their fields die first (#1193). For example,
  replacing `x.a.n` before reading it can put its drop ahead of the
  result's. Keep that drop and every other parameter drop in order.
  Stop at the first statement that is not a drop. A second assignment
  to the result destroys the value of the first one
  ([result cells](semantics-interpreter.md), #448).
- Before adding the assigned parts a dying slot holds, a simple statement
  has only the slots it uses and those it carries through from the slots
  live after it. Only a used slot can be absent from the latter. Searching
  just those uses avoids comparing every live slot with the entire list
  at every statement of a block of declarations followed by reads (#993).
  Theorems `liveStmt_eq_liveHeld` and `liveBlock_eq_blockHeld` in
  `MojoGrimoire.Elab` preserve the complete ordered lists. Removing a
  declaration and placing drops can still take time linear in the number
  of live slots at a statement.
- Inside `__deinit__`, each field of `self` dies on its own, after its own
  last use, and a field never used dies before the body runs. The human
  ruled on 2026-11-15 that the model gets this right from the start. So
  does each field of a `deinit` parameter of another method, `deinit self`
  or `deinit o: Self` (#842): a field moved out is not destroyed, a field
  returned by copy dies once it is read, and the struct's own `__deinit__`
  never runs. Where such a parameter is moved out whole on one branch
  and the branches rejoin, the compiler destroys it whole on the other
  path, which the human ruled a compiler bug (D-0023, #915). A part
  inside a field of such a value that the body assigns, `self.a.x`, is a
  slot below the field's: its old value dies at its last use, before the
  body runs when the body replaces it before any use (#916), and a
  reference to all of such a value keeps alive only the fields used
  through it (#917). The compiler also differs where the body assigns
  such a value whole before any use (#918).
- Explicit drops apply to numbers, texts and lists as to structs (#1592):
  a pointer to a number is dead once it ends. A library range has no
  drop (#239): its private loop copy must remain available when a
  handler resumes iteration. User structs keep their ordinary drops
  even when their names resemble a library range. Values destroyed at the same
  point die as the compiler destroys them: the parameters first, then the
  values that a call made, then the local variables, each the last
  declared first. Fields of a `deinit` parameter, including `self` in
  `__deinit__`, die in the order the operation reads them, directly,
  inside a nested operation or through a reference (#842, #799). In
  `self.b.r = pick(self.b.r, self.a)`, the old `self.b.r` dies before
  `self.a` even when the struct declares `a` first.
  A read through one returned reference groups its origins at that
  operand (#1001). A part of a reference that a call returns is its
  whole origin (`wholeOrigins`, D-0033, #1589): it keeps all of it alive
  and is read where all of it is read. As in liveness analysis, `scopeAfter` and `refPlaces`
  identify those places, and the steps that the program writes to get there
  (`Origin`). Then `originOrder` orders the places for that
  operand. The pin compares the last step of each place first: a parameter
  itself, then an element of a list, then a field (#1538). Places with the
  same kind of last step are ordered by what they are parts of, in the same
  way, and then by name. An element of an array is no step. The rule is
  fitted to probes: it gives the order of all 202 with two origins. Thus
  `pick(c, self.a.x, self.b)` keeps both fields alive through the
  last use of its result and `b` dies first. A four-origin probe with
  fields declared `a, z, e, b` gave `b, z, a.x, e.x` in every argument
  order tested. Reversing the declarations or renaming the fields
  distinguishes this order from declaration order. The same holds for
  a reference returned by a method and for a result passed directly
  to another operation. Where no operation
  reads the fields, at the start of the body or of a branch and after
  a loop, they die in declaration order. Values read by value die in
  the order they are read. A
  parameter is a `var` or `mut` parameter, `self` in a `var self` or
  `mut self` method, the `var`, `mut` and `deinit` parameters dying the
  last declared first, or a field of `self` in `__deinit__` or of a
  `deinit` parameter, wherever its value came from: one assigned again, or
  moved out and back, is still one, and a local variable that a parameter
  was moved into is not (#407). An assigned field of a parameter, a field
  of `self` in `__init__` among them, is a parameter too (#453):
  `self.u = first3(self.u, mk(7), b)` in `__init__`, with `b` a local,
  destroys the old `self.u`, then `mk(7)`'s value, then `b`. So with `p` a `var` parameter,
  `print(p < S(5))` destroys `p` and then `S(5)`, and with `p` a local
  variable, `S(5)` and then `p`; `g(p, l, S(5))` with `l` a local destroys
  `p`, `S(5)`, `l`.
- A copy into a `var` parameter, or into a struct field of a
  `@fieldwise_init` construction that `copiedField` selects, can end the
  source's lifetime (#258). In `gv(y, x[0])`
  the copy of `y` reaches the callee, but the original dies before the
  late getter of `x[0]` if nothing else reads it. In `f(x[0], y, z[0])`
  it dies between the getters. For several copies the last one counts.
  The copies of a call, literals included, are made before its plain places
  are read, so `iv(g.n, c)` destroys `c` and then `g` (#1540). A literal
  reads its elements one by one, and releases the originals of earlier
  copies before them. What its elements before a getter last use dies
  before that getter runs: `[a.n, q[0]]` destroys `a` first (#1582).
  The getter's receiver, places still needed by another operand and
  pending transfers stay live.
- The values that a call made die the last made first (#199). They are
  the temporaries that it borrows, made as its arguments are evaluated,
  left to right; the hidden variables of the temporary origin arguments
  (#80) made in its arguments whose last use is the call, each made before
  its argument's own temporary; the temporaries of the subscripts read late
  among its arguments (#191), made after all of these, when their getters
  are called; and, at the top of an expression statement, the value it
  returns, made last, when it returns a value. A reference that a call
  returns is no value of its own: the statement destroys nothing for it.
  So `g(S(1), S(2), S(3))` destroys `S(3)`, `S(2)`,
  `S(1)`; `g(S(1), same(S(2)), S(3))` the same; `g(S(1), b[2], S(3))`,
  with `b[2]` read late, destroys `b[2]`'s temporary, `S(3)`, `S(1)`; and
  the statement `join(S(1), S(2))` destroys its result, `S(2)`, `S(1)`,
  while `same(S(1))` as a statement destroys only `S(1)`, once, as the
  temporary its argument made (#379).
  This holds for operators, constructions and method calls, at the top
  of every statement and inside `print`, list literals, `and` and `or`,
  at the default level and at `-O0`. A hidden variable made in an
  earlier statement, for a `ref` binding, is a local variable: it dies
  after the call's temporaries. `_ = e` keeps its value until the call's
  temporaries are gone (#250).
- A `return` gets no drops of its own: its value is elaborated, and the
  interpreter destroys what remains after evaluating it. In an `__init__`,
  `return e` initializes `self` (#437): when `e` does not read `self`, the
  value in `self`, when it holds one, is destroyed first, and `e` is then
  evaluated and stored in `self`, as the pin records. When `e` reads
  `self`, `e` is evaluated first, so that it sees the value `self` held,
  and the old `self` is destroyed after it, before its value is stored.
  `e` reads `self` through a `ref` binding that aliases it (`ref r =
  self`, `ref r = self.n`) too, and the model carries those aliases
  through the body. The compiler places that destruction after the last
  use of `self` inside `e`; a print from the rest of `e` can therefore
  come in another order than the model gives it (#673).
- Elaboration returns, with each elaborated expression and place, the
  slots that the input uses and transfers from and those that the output
  destroys, so no operation or subscript walks its operands again
  (`MojoGrimoire.Elab.OperationFacts`,
  `MojoGrimoire.Elab.OperationTransfers`). A chain of operators (#283) or
  of indices (#1118) is elaborated in time linear in its depth. The lists
  of destroyed and transferred slots are read only for what they hold, so
  they are proved to hold what walking again would find, in any order.
