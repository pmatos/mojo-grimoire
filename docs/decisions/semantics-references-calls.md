# Current decisions: fields of calls that return references

This page continues [semantics-references.md](semantics-references.md) with
`f(p).a`, `f(p)[0]` and `f(p).m()` (#83). The compiler reads each as a
field, element or method of the location the reference names.

## What holds

- The parser keeps the call inside the place as `Place.deref`. The interpreter
  runs it when evaluation reaches that operand. For example,
  `print(arg(2), same(p).a)` runs `arg` first. The call can be skipped by
  `and` or `or`, and a `while` runs it at every test. A call in a subscript
  runs when its index is evaluated. The location is read late (#76).
- A call at the root of a write runs before the index and the value. Inference
  binds that location once in the same block. A call in the value stays
  there.
- An augmented target whose indices run a call, or that contains a
  reference call, saves its other indices too, in order, as in
  `a[same(p).a] += arg(2)` (`bindTarget`, #1538). So the read and the
  write use one evaluation. A constant, computed or not, stays in place, so
  that its value is still checked before the program runs. So does a place
  that is the index of a subscript read late, of an `Int` or of a struct
  with a getter and a setter (`lateBase`), which the pin reads after the
  value (`indexStays`); of one that runs a call, only the calls in it are
  saved, a reference that a call returns as a reference, and a late
  subscript in it stays, its own indices saved in turn (`lateSave`). A key
  of such a struct is saved with its own type, whatever it is (#1582). A
  struct's getter that returns a reference is such a call, in
  an index and in the target itself (`getterCalls`). An element of an `Int` has no reference of
  its own: the element that holds the `Int` gets one (`bindElement`). An element that a later saved index subscripts is bound to a
  reference before that index, or a call in a late one, runs: in `rows[f()][g()] += 1`, the pin
  checks the bounds of `rows[f()]` before `g()`, and rejects a `g` that
  removes elements from `rows`. A target without a reference call stays as it
  is when it has an error or its indices run no call, which keeps the order
  of errors.
  For `a[i] = change(i, p).a` the pin takes a list index before `change`,
  while a custom setter can read `i` after the call.
- Within each function, every occurrence gets its own internal key,
  which a source identifier cannot name. The checker and elaboration use it to track origins,
  mutability, exclusivity and lifetimes through the same paths as a
  `ref` binding. Computing the origins runs no user code. The receiver
  and arguments are checked at the operand, preserving diagnostic order.
  The source printer emits the call itself.
- A mutation of a list can invalidate a reference already obtained from
  it. A later call that borrows a current element gets a fresh reference,
  including when a loop tests its condition again. Locating a result for
  a binding reads no field. A later read still requires the value to be
  initialized, including through a consumed argument.
- A call returning a value, `len` included, remains outside the subset
  (#206). A successful `List.index` search has fresh storage (#1473).
  An unresolved call goes to the checker. A free function the program
  does not declare still gets the wrong class there (#1135). Assigning
  directly to the result of a call is separate (#1010).

## Rejected

- Hoisting every call before its statement: `print(arg(2), same(p).a)`
  would run `same` first.
- A reserved callee name for each field: it repeats index, method and copy
  on expressions.
