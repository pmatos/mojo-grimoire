# Current decisions: semantics, references

This page continues [semantics.md](semantics.md) with the static checker's
decisions on references.

## References

`ref x = e` bindings and functions that return `ref [a, b] T` follow these
choices (#18):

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
- A use of a reference needs every origin initialized, so a value moved
  away cannot be used through a reference to it. Binding a reference to a
  place, or returning one, is no such use: a bare or field place may be
  moved away or never initialized, and only a later use of the reference
  is `uninitializedUse`, as the compiler does (#523). The container of a
  subscript is read while the binding locates its element, so it must be
  initialized. A place reached through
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
  binding to the place itself, `ref r = a^.k`, may still change it.
- An origin names only `read`, `mut` or `ref` parameters, and a returned
  reference must stay within the function's origin (`escapingReference`).
  A `read` parameter of type `Int` or `Bool` has no memory origin, so an
  origin that names one is `escapingReference`, as the compiler reports
  it ("value of type 'Int' doesn't have a memory origin in origin
  specifier", #225). The compiler finds it as it resolves the origin's
  names in order, after the types of the parameters and the result and
  before a `None` result and the other parameters' conventions, so
  `def f(var b: Int, a: Int) -> ref [b, a] Int` is `escapingReference`
  too. The compiler resolves some declarations before the function
  first: those declared before it, with each struct's fields and
  initializer, and what a body before it calls or uses (#231). The model
  reports the error only when no declaration that may come first has an
  error in its signature, its origin or its fields (`resolvesBefore`);
  otherwise it reports that other error, as before. The human ruled on
  2026-12-02 for a broad rule (#163): the declarations that may come first
  are those before the function, then, until nothing more joins, every
  function, struct or method whose name, or for a struct whose field's
  name, appears in the text of the function or of one that has joined.
  The set may be larger than what the compiler resolves first; then the
  model gives the other error where the compiler gives this one, as it
  did before #225. It also keeps the error it reported before when a
  struct in that set declares no destructor and has a field of arrays on
  a rejected cycle, which the compiler reports as it resolves the struct,
  and in any program that declares a struct named like a type of the
  prelude, such as `Int`, which the parser reads as the builtin type
  (#452).
  A field or a list element has an origin of its own and may not be
  returned, as the compiler does (#56, #67): `return p.a`, or `return
  xs[0]` for a list `xs`. An element of an array may be returned.
- A reference overlaps what its origins overlap, for argument
  exclusivity. A reference through another reference points into the same
  place of each of the other's origins.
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
  read of `r` is rejected.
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
  of `b` after its move, as the call takes `b` before. A literal
  nested in a literal operand is built in its turn, before its later
  siblings: `print(r > [[b[0]], b^])` runs. That it reads its places after
  the operation's later operands, as in `print([[v[0][0]]], v[0])`, which
  the compiler rejects, is not modelled yet (#308): the model runs it, as
  `main` did.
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
  when the value is a call that builds its result in place and is passed
  `mut` the list, or a place that holds it: `xs[0] = xs.pop()`. A call
  builds its result in place unless it returns an `Int`, a `Bool`,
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
  their values live until the reference's last use. Binding a reference is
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
  array of `Int` alive for a call such as `show(id(5))`. In an index
  expression the reference must remain valid until the index has read
  it. The timing of ordinary locals last used in an index is tracked in
  #377. A subscript that Mojo reads late (#191), as in `same(s[1])`,
  still has the lifetime described in #378.
- The checker accepts a temporary origin argument only where elaboration
  keeps it alive. So it keeps these rejected as before #80, where the
  compiler accepts them, until the issue named:
  - a temporary in a place's index, as `print(xs[pz(same(mk(1)))])`, is
    `implicitCopy` for a `T` that cannot be copied (#377). The checker
    accepts it at first, so that a program with a later error gets the
    compiler's class, as #356's programs do. A program that it then
    accepts is checked again, rejecting it
    (`MojoGrimoire.Check.checkProgram`);
  - a late subscript as an origin argument of a `ref` binding, as
    `ref r = rpick(s[1], P(5), True)`, or of a call that is one in turn,
    as `ref r = psame(rpick(s[1], P(5), True))`, is `notAPlace` (#378);
  - an expression statement that returns a reference through one bound
    to a temporary, as `psame(r)` after `ref r = psame(pmk(1))`, is
    `notAPlace` (#379).

  A mutable location passed to a `ref` parameter or a `ref self` receiver
  must be exclusive (#381). Its other possible origins may be ordinary
  variables or temporaries. After `ref r = pick(y, z, True)`, passing `r`
  and `y` by `ref` in the same call reports `argumentExclusivity`. The
  same rule rejects passing a list by `ref` and a reference to one of its
  elements by `read`. Two immutable borrows may overlap. Forwarding a
  `ref` parameter preserves its caller-dependent mutability through a local
  binding or a call returning that reference (#139). Returning a reference
  through a `read` parameter makes the result immutable even when the
  original variable may change.

  Every element of a list or an array counts as one location, so two
  elements may alias, as `a[0]` and `a[1]`; distinct fields of elements,
  as `a[0].w` and `a[1].k`, do not. An element of a list passed mutably
  to `ref` does not clash with the list, or a place holding it, passed
  immutably, as the compiler accepts `inspect(xs[0], xs)`; the callee may
  change neither. It still clashes with the list passed mutably and with
  another element, and an array element has no such exemption. The
  compiler accepts an element passed `mut` beside its list passed
  immutably too, but what the callee then reads of the list depends on
  the optimization level: a compiler bug, D-0017, whose fixed compiler
  rejects it, and an element passed through a `ref` with a mutable
  origin too, which the model must reject once it parses one (#557).
