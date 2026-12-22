# Current decisions: semantics, elaboration and the interpreter

This page continues [semantics.md](semantics.md) with the choices for the
interpreter, which runs the elaborated program; elaboration is on
[semantics-elaboration.md](semantics-elaboration.md).

## ASAP elaboration

Elaboration is on [semantics-elaboration.md](semantics-elaboration.md).

## Byte layout

On the pinned x86-64 target, `Int` and thin function values take eight bytes each, `Bool` one and a
list header 24. Only `Bool` has byte alignment among these types.
An array repeats the size of its element and retains its alignment even
at length zero. Lay out a struct in declaration order, aligning each
field at its start and rounding the final size up to the greatest
alignment. An empty struct has size zero and alignment one.

These are the sizes and alignments measured with `std.sys.size_of` and
`align_of` and checked against `List.byte_length()` on the pin (#1218).
For example, placing `Array[Int, 0]` between two `Bool` fields takes the
size from two bytes to 16. A nested list occupies its header alone as a
field or element. The byte count of a list's elements is its length
times their padded size, as a signed `Int`, regardless of capacity.

`MojoGrimoire.Core.Layout` defines this arithmetic. A call takes the
size from the declared element type when inference types it
([the methods of a list](semantics-list-methods.md#the-methods-modelled)).

## The interpreter

The interpreter, `MojoGrimoire.Interp`, runs an elaborated program with
fuel (#21). Its outcome is the class of error that rejects the program, or
the lines printed and how the run ends. These choices were confirmed or
corrected against the compiler's recorded results (#25):

- `Int` is 64-bit and wraps around on overflow. `//` rounds toward
  negative infinity and `%` takes the sign of the divisor. Both give 0 for
  a zero divisor, as Mojo's standard library defines them. An integer
  literal expression keeps its exact value until it becomes an `Int`
  ([semantics-comparisons.md](semantics-comparisons.md#comparisons-of-arrays-and-lists)).
  The other number types follow [numbers](semantics-numbers.md).
- An index out of bounds stops the run with an error. A negative index
  is out of bounds: Mojo's `List` does not count from the end.
- A reached [length query above `Int.MAX`](semantics-subset.md#outside-the-subset)
  has no ruling yet (#239). The `outside` signal stops evaluation
  immediately, including cleanup. A Mojo handler cannot catch it and a
  `finally` block cannot override it. The outcome carries the explanation
  and the lines printed up to that point. A branch skipped by ordinary
  control flow never requests its length. The scalar call grammar
  admits `len(range(-1, 9223372036854775807))`. Its `outside` result
  does not satisfy `Allowed`, so this case remains open for soundness
  while the proofs are parked.
- An operand that is a place passed by value, an argument, an operator's
  operand, a list element or a printed value, is located in order but read
  only once every operand of its operation has been evaluated, as the
  compiler does: `f(a.id, g(a))` sees what `g` did to `a`. So is an
  operand that is a call returning a reference (#76): `print(pick(a, b,
  True), bump(a))` sees what `bump` did to `a`. A literal operand is located the same way but built only when read,
  so its element places die then, its elements are read in source order
  but the transfers among them last, and a call's literal
  argument is built when the call reads its arguments (#315):
  `print([x], bump(x))` prints `[2] 2`. Its other elements are evaluated
  in turn, and what the later operands use lives through them (#671):
  `show([g.n + 1], bump(g))` adds before `bump` runs, and `g` lives
  until `bump` is done. A literal of which a list or an array type is
  expected, as the value of a declaration, an assignment or a `return`,
  not an operand, builds
  each literal among its elements, at any depth, in its turn (#1397):
  `var ys: List[List[Int]] = [[x], [bump(x)]]` gives `[[1], [2]]`, while
  `f([[x], [bump(x)]])` passes `[[2], [2]]`, and so do
  `qq.append([[x], [bump(x)]])` and the untyped `var q = [[x], [bump(x)]]`.
  Such an inner literal destroys what it last uses once it is built: in
  `var q: List[List[Int]] = [[s.v], [rd(s.w)]]`, with `s` a struct that
  has a destructor, `s` dies before `rd` runs. The operand of a unary
  operator, of `and` and of `or` is read at once, as the compiler does. An
  `Int`, a `Bool` or a `TrivialRegisterPassable` struct passed to a `read`
  parameter, or as a `read` receiver, is passed by value (#217).
- A `var self` receiver `q^` and a `var` argument `x^` are moved after
  the arguments' late getters have been called, and after the other
  operands have been read, not with the copies into `var` parameters: the
  callee sees the getters' changes, and `q` or `x` is left blank only
  then (#572). A `read`, `ref` or `ref self` position borrows the
  transfer instead, so the place stays live.
- The built-in, no-argument `copy` accepts either spelling in core terms
  (#630). Evaluation treats the method form as an explicit copy: it runs the
  drops due before it, then reads the initialized receiver once, including
  its elements, then those due after it. A declared struct method named `copy`
  keeps its own behavior.
- A `break` ends its innermost loop and a `continue` goes on to the
  loop's next test; each gives back the levels of the call-depth budget
  that the steps it leaves held, as a `return` does (#276).
- `print` writes its values separated by spaces: an `Int` in decimal, a
  `Bool` as `True` or `False`, and a list or an array as `[1, 2]`, its
  elements written so and separated by `, `, `[]` when it is empty (#41).
- A struct without a `__deinit__` has its fields destroyed in declaration
  order, and a list its elements in index order. A variable of struct type
  declared without a value holds the blank of its type, the struct with
  no field assigned, and a value taken out of a place leaves its blank:
  so its fields can be assigned one by one. Reading or printing a value
  requires it to be initialized. A read through a reference to a destroyed
  value gets `stuck` at the read, and a second destruction gets `stuck`
  too (#31). An assignment through a `ref` binding checks the part of its
  referent that it writes, up to the first subscript, before evaluating
  the new value, since other parts may have died (#917), and since
  evaluation itself may destroy
  the old value during in-place construction. Cleanup at scope exit
  destroys only what the scope still owns. For example, when one branch
  moves a local away, cleanup destroys it only on the other branch. The checker rejects a struct that
  would reach destruction partly built (#51, D-0003).
- A temporary passed to a borrowing parameter is destroyed right after the
  call, after the parameters and before the local variables whose last use
  the call is (#407); the unused value result of an expression statement is
  destroyed at once, before the call's temporaries (#199), and a reference
  result is not a value, so it is left alone (#379). A parameter, or a
  local variable, that a reference the operation returns may point into
  dies after those, once the statement has read that reference (#422).
- An expression statement that is a place, `p^` included, only locates it:
  it reads the place without copying it, as `_ = p` does (#250), and `p^`
  there moves nothing (#400). Locating reads only what it goes through: the
  subscript of an element reads the list, the array or the `Int` it
  indexes, and `q^` borrows `q`, so each must be initialized and is a use,
  while a bare variable or a field of one is located without being read, so
  a value moved away may still be there and the value dies at its previous
  last use. A place with a getter is a call, whose value dies at the
  statement. A call that returns a reference as a statement destroys
  nothing of its own: the reference belongs to what it points into, and
  what dies at its last use dies there (#379).
  A temporary origin argument of a call that returns a reference can
  outlive the call. Its location stays live for the reference's last use,
  including when it holds a scalar (#31, #80,
  [semantics-references.md](semantics-references.md#references)).
- An assignment evaluates the indices of its place first, outermost
  first, each replaced by its value, and stops at an index out of bounds,
  as the compiler does (#205). The value's drops of the assigned element
  name the places those evaluated indices give, not the expressions
  written for them, so that the index is evaluated once (`locatedDrops`).
  The assignment then evaluates its value, locates the element in the
  list as the value left it, which the value cannot change (#1396), and
  destroys the old value after
  storing the new one, unless elaboration destroyed it first: a value that
  an operation builds in place destroys its old element before it runs
  (#309). Through a whole `ref`
  binding, `r = f(…)`, where `f` is a function, a method or an initializer that
  builds a dropped value, and `e` reads by reference no place that `r`
  may point into, nor a place that holds one,
  the old value dies once `e`'s operands are read, before it runs, the
  last of what dies then: the compiler builds the new value in place
  (#251, #444). A place overlaps another when it is the other, a part of
  it, or a place that holds it, unless a field name tells them apart at
  the same depth; elements are compared by their place, not their index,
  since two indices may agree at run time. So `ref f = p.a` then
  `f = g(p.b)` builds in place, while `f = g(p.a)`, `f = g(p)` and
  `ref f = l[0]` then `f = g(l[1])` leave the old value to the store. A
  list literal, `p^`, a call that returns a reference and a value that
  builds nothing in place leave it to the store. When the operation at
  the top of the value reads the old value where it is, not copied into a
  `var` parameter, the compiler destroys it with the values
  that the operation last uses (#252): a whole variable's in its place
  among them, as the last use of the variable, and the new value, if
  nothing reads it, after them all; a field's in the place of its
  variable; an element's, or what a `ref` binding points to, at the
  store, after them all. Those before it die before the store. The
  operation reads a whole variable or an assigned field where it is
  through a `ref` binding to it, or through a call that returns a
  reference to it, too: `ref r = a; a = first(r, b)` and
  `a = first(viewt(a), b)` destroy what `a = first(a, b)` does, in the
  same order (#453). A variable that holds the assigned field, and that
  nothing reads after the statement, dies after them all, as a whole
  variable's unread new value does: `h.u = first(h.u, b)` with `b`
  declared before `h` destroys the old `h.u`, then `b`, then `h` (#453).
  It dies whole, so the operation destroys none of its other assigned
  parts, a `var` parameter's included, but when a reference that the
  operation returns may point into it, it dies in that reference's group
  (#422). An
  assignment into an `Int`'s element
  locates the `Int` and evaluates the index first, and reads the index after the value (#127). The
  checker checks the indices before the value too, so the value sees what
  an index moves out or changes, then that the place may be changed
  (#174). An index's error of a later pass than typing waits for the
  value's errors of earlier passes (#280).
- `return` evaluates its value, then destroys what the function still
  owns, in declaration order. In an `__init__`, a `return e` destroys the
  value in `self` if it holds one, before it evaluates `e`, and `e` becomes
  `self`; a bare `return` leaves `self` as it is. In a function or a method
  whose `out` parameter other than `self` is the result (#448), the caller
  gives it no argument: the call binds it to a fresh cell of its type,
  which the body fills, and the call reads that cell once the body returns.
  `return e` initializes the cell with `e` as the assignment to the
  parameter does, destroying the replaced value first; a bare `return`,
  or falling off the end, leaves the cell as it is, and one left without a
  value is a use of an uninitialized value (`uninitializedUse`), not one
  uninitialized at exit. The function never destroys the result:
  its value is the call's.

The store never reuses a location (`Interp/Machine.lean`): every by-value parameter,
declaration and temporary keeps its cell for the rest of the run. This is
a cost in time and memory, not a difference in results, and was not
checked against the compiler. One case is known (#210): a struct
temporary on the left of `and` or `or`, as in `mk(i) and …`, gets one
more cell each time it is evaluated, besides the cells of the calls that
build it, so a million such tests keep at least a million more cells. The
human ruled on 2026-11-30 to keep the rule rather than free the cell.

Operands, arguments, list elements and printed values are evaluated left
to right, and a method-shaped built-in copy uses the explicit-copy
operation.

Every step of evaluation spends one unit of fuel: a run that spends it
all stops with `outOfFuel`, so every run ends, as does one whose calls
nest too deep (`nested`).

## The depth of calls

The depth of calls is on its own page:
[semantics-call-depth.md](semantics-call-depth.md).
