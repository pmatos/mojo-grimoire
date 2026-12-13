# Current decisions: semantics, references

This page continues [semantics.md](semantics.md) with the static checker's
decisions on references.

## References

`ref x = e` bindings and functions that return `ref [a, b] T` follow these
choices (#18):

- The checks of a nested call may reuse the places and mutability of its
  origins while the variables in scope and the strictness of origin
  checking agree. See [nested calls](semantics-references-invalidation.md#nested-calls)
  for when this applies and how to keep the rules in sync (#305).
- A reference's origins are the places it may point into: the place it is
  bound to, or the arguments passed to the parameters a returned
  reference's origin names. For a `ref` binding, those arguments must be
  located operands: places, or calls that return a reference, whose
  origins are those of their own origin arguments (#69). An origin
  argument may be a temporary, as the compiler allows (#80): `ref r =
  same(T(1))`, `ref r = first([1, 2])`. It is left out of the origins, and
  the reference may not be changed through it: `r.v = 7` is
  `immutablePlace`, as the compiler reports it ("expression must be
  mutable in assignment"). The temporary lives until the reference's last
  use, as the last bullet says. A `return` of a reference that may
  point into a temporary, `return r` after `ref r = pick(T(1), x, True)`
  or `return same(r)`, is `escapingReference`, as the compiler reports it
  ("cannot return reference with incompatible origin"): the binding
  remembers that it may (`MojoGrimoire.Check.tempOrigin`). A `return` of
  the call itself, `return same(T(1))`, is `escapingReference` too, as
  the compiler reports it (#366): the call leaves the temporary out of
  its origins, and the return compares the result type first
  (`MojoGrimoire.Check.refReturn`).
- A `ref` binding needs a place with a memory origin. A `read` parameter,
  or a method's `read self`, of a type that Mojo uses by value
  (`MojoGrimoire.Check.byValueIn`), such as an `Int` or a
  `TrivialRegisterPassable` struct, is passed by value, so it is a copy,
  and so is each of its fields, at any depth: `ref c = a`, `ref c = a.x`
  and `ref c = self` in a `read` method are `escapingReference`, as the
  compiler reports it ("value of type 'T' doesn't have a memory origin in
  'ref' binding", #569). A `mut`, `ref` or `var` parameter, a local
  variable, and a `read` parameter of a type used by location, such as a
  `List` or a struct without `TrivialRegisterPassable`, keep their memory
  origin, and the binding is accepted. The error comes after a duplicated
  name and after the place is typed, and before any error of a later
  phase: `ref c = a.nope` is `unknownAttribute`. A returned reference to
  such a place is rejected by the rules for a returned reference below: an
  origin that names a `read` parameter of a type used by value is
  `escapingReference`, and so is a returned place that no origin reaches.
  A place through the element of an `Int` has no memory origin either
  (#127). A `ref` binding written on one, `ref r = k[0]`, is
  `escapingReference`, as the compiler reports it. Passed to a `ref`
  parameter, though, `k[0]` is an immutable temporary (#222): the call
  receives a copy in a cell of its own, and the reference it returns
  points into that copy. `ref r = same(k[0])` is accepted, the binding
  remembers that it may point into a temporary (`tempOrigin` counts the
  element of an `Int`), and a later change of `k` does not reach it:
  `ref r = same(k[0]); k = 9; print(r)` prints `7`.
- A use of a reference needs the same place in every origin initialized,
  so a value moved away cannot be used through a reference to it, while
  `r.a` after `ref r = w` needs only `w.a`: a part that remains of a value
  whose other parts died or were moved out can be used through it, as the
  compiler does (#917). Binding a reference to a bare variable or field,
  or returning one, only locates it (#523). It may be uninitialized or
  moved out. Reading through the reference before the place is assigned
  gives `uninitializedUse`. Assigning the place first works (#132).
  After `var x: Int`, `ref r = x` and `x = 1`, `print(r)` prints `1`.
  A subscript reads its container while locating the element, so binding
  `ref r = xs[0]` already needs `xs` initialized. A place reached through
  an invalidated reference is still `invalidatedReference` at a binding or
  a return. A value cannot be
  transferred out through a reference: `t^`, `t.f^`, `t^.f` and
  `t^.m(…)` on a reference `t` are rejected as `transferFromElement`, as
  the compiler does ("expression does not designate a value with an
  origin"), whether `t` is bound to a place or to a call that returns a
  reference, whether it may be changed or not, even when its origins are
  moved away or invalidated, and when `t^` is passed to a `mut` parameter,
  of a function or an initializer: the compiler rejects the transfer
  before it looks at the origins or matches the argument. A `ref` or a
  `read` parameter stays `transferFromBorrowed`, also passed to a `mut`
  parameter (#85). `t^` of type `Int`, `Bool` or
  `None` is the place `t` (#50, #131).
- A reference may be changed when every origin allows it: a `mut`
  parameter does, a `ref` parameter as its argument does, a `read`
  parameter does not. A place reached through `p^` passed to a `ref`
  parameter or a `ref self` receiver does not, as the compiler does (#91):
  it borrows such a place as a value that cannot be changed, so after
  `ref r = a^.me()` or `ref r = pick(a^.k)` a change through `r` is
  rejected (`immutablePlace`), and the call changes nothing. A `ref`
  binding to the place itself, `ref r = a^.k`, may still change it, but
  not one to an element reached through `p^`, `ref r = p^.l[0]` or
  `ref r = l^.__getitem__(0)`, which the compiler passes to the getter as
  a value that cannot be changed (#931). Such a reference is subscripted
  as one that may not change either.
- A function that returns a reference returns a location. A value, such
  as a literal, `None`, an arithmetic result or a call that returns no
  reference, is checked against the result type first, then rejected as
  `escapingReference`, since it has no memory origin ("value of type
  'Int' doesn't have a memory origin in return value", #835, #1016). With
  a result `ref [a] None`, reaching the end of the body is
  `missingReturn`, a bare `return` and `return None` are
  `escapingReference`, and `return a` of a `List[Int]` is `typeMismatch`.
- An origin names `read`, `mut`, `ref` or `var` parameters, and a
  returned reference must stay within the function's origin
  (`escapingReference`).
  A register-passable type (`Int`, `Bool`, or a struct declaring
  `TrivialRegisterPassable` or `RegisterPassable`) can supply an origin
  only through `ref` (#225, #888). The compiler rejects a `read` parameter
  of a type used by value (`byValueIn`) as it resolves the origin's names
  in order, after the parameter and result types ("doesn't have a memory
  origin in origin specifier"). Once every name resolves, it rejects a
  `mut` or `var` parameter of either kind, and a `read` parameter of a
  struct declaring `RegisterPassable` ("cannot return 'a's origin").
  Both are `escapingReference`, as the human ruled on 2026-11-30 and
  2026-12-02. The latter message names the type. For `mut` and `read`
  it also recommends a `ref` argument with a `MutOrigin` or an
  `ImmOrigin`, respectively.
  At a call or method lookup the model reports the error there (#231,
  [the order](semantics-error-order-types.md#resolving-a-signature-where-a-body-first-uses-it)).
  At a declaration it checks that no earlier declaration may fail first
  (`resolvesBefore`). Another register-passable origin gives the same
  error, so two such origins never hold each other back. The human chose
  a broad rule on 2026-12-02 (#163). Start with earlier declarations
  in the [type phase's order](semantics-error-order-types.md#the-order-of-the-type-phase),
  grouping overloads where their name first appears (#854). Add
  functions, structs and methods named in what has joined,
  including structs named through a field, until nothing more joins.
  For a method, start with all free functions and structs and the
  earlier members. The current declaration contributes no names. Its
  body comes later, and `resolveSignature` already resolves what its
  parameter and result types reach. So a plain `r: R` does not bring
  forward a later `R`'s fields (#225). The set may still include more
  than the compiler resolves first, so the model can report the other
  error. A struct in that set with no destructor and a field of arrays on
  a rejected cycle also comes first. A struct named like a prelude type
  can still be read as that builtin (#452).
- A `var` parameter in the origin dies with the call (#888). The call
  consumes its argument, so the reference it returns names the place `p`
  of the argument `p^`, which stays uninitialized until it is assigned
  again. Binding the reference with `ref` or calling the function as a
  statement uses nothing; using the call's value, or the binding while
  `p` is uninitialized, is `uninitializedUse`, and once `p` is assigned
  again the binding reads from its new value. The body may return the
  parameter itself or an element of an array. A field or a list element
  has its own origin (`escapingReference`). The model rejects a call that
  passes a temporary there as `uninitializedUse`, though the compiler accepts one
  whose reference is never read (#1043).
  A field or a list element has an origin of its own and may not be
  returned, as the compiler does (#56, #67): `return p.a`, or `return
  xs[0]` for a list `xs`. An element of an array may be returned.
- A reference overlaps what its origins overlap, for argument
  exclusivity. A reference through another reference points into the same
  place of each of the other's origins.
- A reference into an element of a list, an array's included, is
  invalidated by a change of the list or by a subscript of an array that
  holds it; the changes that do so, and those that do not, are in
  [semantics-references-invalidation.md](semantics-references-invalidation.md).
- A place operand that goes through a list element is located before the
  operands after it are evaluated, and read once they all are. A later
  operand that changes the list invalidates it, and the model rejects the
  operation, as the compiler does: `print(xs[0], xs.pop())`. A literal
  operand is built from its elements only once every operand of its
  operation is evaluated, so its element places are read then too:
  `print([xs[0]], xs.pop())` and `[xs[0]] == [xs.pop()]` are rejected
  (#282). A literal passed to `len` is built, and read, at once. A later
  operand that transfers a place gives it up only once the literal is
  built: `print([b[0]], b^)` runs, but `print([b[0]], take(b^))` is a use
  of `b` after its move, as the call takes `b` before. A literal nested in
  a literal operand, at any depth, is built in turn: its places are read
  after the operation's later operands, so `print([[v[0][0]]], v[0])` and
  `print([[[v[0][0]]]], v[0])` are rejected, but before the literal's own
  transfers move, so `print(r > [[b[0]], b^])` runs. A later sibling call
  runs first and invalidates them; a call taking a sibling's transfer, or
  a later operand's call taking the literal's own transfer, runs first and
  leaves them uninitialized (#308).
- An assignment through a reference into a list element is rejected
  (`invalidatedReference`) when its own value invalidates the reference:
  `ref e = xs[0]; e = grow(xs)`. The compiler accepts that and stores into
  a stale element, as it does for `xs[0] = grow(xs)`; the human ruled on
  2026-11-16 that this is a compiler bug (#57,
  [D-0002](../conformance/decision-log.md)). The model checks the index
  of `xs[0] = grow(xs)` against the list before the call, as the
  compiler does, then locates the element again once the value is
  evaluated, and stores into the grown list. It keeps
  rejecting the `ref` form, since running it could leave the interpreter
  stuck when the call shrinks the list.
- An assignment into a list element is rejected (`argumentExclusivity`)
  when a call builds its result there and takes the list or a place
  holding it by `mut` or by a possibly mutable `ref`. For example,
  `xs[0] = xs.pop()` is rejected. So is
  `xss[0] = List[Int](pick(xss, ys))` when `pick` returns a reference
  into either `mut xss` or `ref ys` (#139). The same holds for
  `mk(ref x: List[Int]) -> List[Int]`, even through a local binding
  of the reference. With `ys` passed by `read` both assignments work.
  Neither form of `ys` lets `mk` take the reference by `mut`
  (`immutablePlace`). A call builds its result in place unless it
  returns an `Int`, a `Bool`,
  `None` or a reference. `pop` always does, since its result has a generic type.
- A call that returns a reference, used as a value, copies the value
  implicitly, but as an operand of a comparison of two arrays or two
  lists, which reads it by reference
  ([semantics-comparisons.md](semantics-comparisons.md#comparisons-of-arrays-and-lists)).
  Printed, an operand of a binary operator other than `and`
  and `or`, an argument passed by value or an element of a list or an
  array literal, it is read only once every operand of the operation is
  evaluated, as the compiler does (#76). Its origins must then still be
  initialized (`uninitializedUse`), and not invalidated by a later operand
  (`invalidatedReference`): `print(pick(xs[0], b, True), xs.pop())` is
  rejected. An origin argument that is a temporary is left out, and the
  others are checked: `print(pick([1], b, False), eat(b^))` is rejected.
  The temporary lives until the reference is read, as the last bullet
  says (#98). The
  operand of a unary operator, `and` or `or` is read at once. Passed to
  `len`, or to a `read`, `mut` or `ref` parameter, it is a location when it is a located operand, as the compiler does
  (#69): it is not copied, it
  overlaps what its origins overlap for argument exclusivity (`n(first(xs),
  xs)` is rejected when `n` takes its second argument `mut`), it must be
  mutable for `mut` (`immutablePlace`), and the call changes its origins
  as it would a place. Its origins must still be initialized, and not
  invalidated, once the call's later arguments are evaluated. An `Int` or
  a `Bool` passed `read` is copied, and a `var` parameter copies it
  implicitly. One with a temporary origin argument is passed so too, the
  temporary left out of its origins, as the compiler accepts
  `pz(same(T(1)))` for a `T` that cannot be copied (#80); passed `mut`,
  it is `immutablePlace`. The temporary dies once the call it is passed to
  is done.
- Elaboration counts each use of a reference as a use of its origins, so
  their values live until the reference's last use. A reference bound to a
  place with no subscript, such as `ref r = self`, is the exception: a use
  of `r.a` is a use of `self.a` alone (#917). Binding a reference is
  not a use of the place it binds (#523): a `ref` binding that no later
  statement uses leaves the place to die at its previous last use, as the
  compiler does, and a chain of unused bindings, `ref r = v` then `ref s =
  r`, uses neither. A place reached through an element of a list or an
  array is read by the subscript that locates it, and a place reached
  through `p^` reads `p`, so the value the place starts from dies after the
  binding, and the binding's other expressions use their
  slots as usual: the arguments of a call that returns a reference, and
  the indices of a place, keep what they read alive through the binding,
  and a temporary origin argument dies there. A call that returns a
  reference, passed by reference, keeps its origins alive until the
  operation it is passed to is done: `len(first(xs))` destroys `xs` right
  after `len`, as the compiler does. Read by value, it keeps them alive
  until the operation's operands are read, and those that die then are
  destroyed the last declared first, in the order the operands are read
  (#76). Before #76 they were destroyed when the inner call returned, so
  the interpreter read a destroyed value (#94). The value of a `return`
  reads it first, then destroys them in the same order: the parameters
  first, then the local variables, each the last declared first. Each binding
  applies within its lexical block. References with the same name in
  sibling branches keep their respective origins alive.
- Each use of a returned reference reads the places named by the result's
  origins at one operand position (#1001). For fields of one `deinit`
  parameter, [shorter paths come first](semantics-elaboration.md),
  then paths of equal length in field-name order. Separate references
  keep their own operand positions. A direct `ref r = self` therefore
  leaves `print(r.z.id, r.b.id)` in `z, b` order. Elaboration uses
  `scopeAfter` and `refPlaces` to identify the same places as liveness
  analysis, then `originOrder` orders those places for one operand.
- A temporary origin argument lives as an unnamed local variable declared
  where it is made, as the compiler keeps it (#80, #31): until the last use of the
  reference that points into it, and it dies then with the values that
  die there, as the one declared last; when that last use is the call in
  whose arguments it is made, it dies with that call's temporaries, the
  last made first (#199). `print(vv(same(P(1))), f(2))`
  destroys it right after `vv`, `same(mk(1)) + same(mk(2))` destroys
  both after `__add__`, the second first, and `ref r = same(T(1))` keeps
  it until `r`'s last use. Elaboration gives it a hidden variable,
  declared with no value right before its statement, in the same block
  (`MojoGrimoire.Elab.tempBlock`); in a `while` condition, each run of
  the condition makes and destroys it. This also keeps an `Int` or an
  array of `Int` alive for a call such as `show(id(5))`. A value last
  used in an index dies when the index is read, before the place it
  indexes is read or assigned, and a temporary origin argument in an
  index is a hidden variable like any other (#377, #306). A subscript
  that Mojo reads late (#191), as in `same(s[1])`, is one of these
  temporaries too: elaboration gives it a hidden variable, filled when
  its getter is read, once the arguments after it are evaluated, so it
  is declared after theirs and dies before them, at the last use of the
  reference (#378).
- The checker accepts a temporary origin argument wherever elaboration
  keeps it alive, in a place's index too (#377). It keeps these rejected
  as before #80, where the compiler accepts them, until the issue named:
  - an expression statement that returns a reference through one bound
    to a temporary, as `psame(r)` after `ref r = psame(pmk(1))`, is
    `notAPlace` (#379).

## Argument exclusivity

A mutable borrow by `ref`, including `ref self`, must be exclusive
(#381). After `ref r = pick(y, z, True)`, passing `r` and `y` by `ref`
gives `argumentExclusivity`, even if `z` is a temporary. So does
passing a list by `ref` and borrowing an element by `read`. Two
immutable borrows may overlap. A binding or returned reference
preserves a `ref` parameter's caller-dependent mutability (#139).
Returning a reference through a `read` parameter makes it immutable.

A `read` borrow, including `self`, counts as mutable for exclusivity
when several origins all pass on mutability (#86). The compiler rejects
`first(pick(a, b, True), b)` even if `pick` selects `a`. A single origin,
a read-only origin or a copy passed by value permits both reads.

All elements of a list or array may alias. Distinct fields such as
`a[0].w` and `a[1].k` do not. Borrowing a list element by `ref` or
`read` allows an immutable borrow of its list or a place holding it,
as in `inspect(xs[0], xs)`. The callee may change neither. A mutable
borrow of the element still clashes with a mutable borrow of its list
and with another element. Array elements have no exemption.

The compiler accepts a list element passed `mut` beside its list
passed immutably, but what the callee reads depends on optimization.
The fixed compiler rejects this (D-0017), including a `ref` with a
mutable origin once the model parses one (#557).
