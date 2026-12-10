import MojoGrimoire.Interp.Args

/-!
The methods of a list that change its elements in place or read them,
beyond `append` and `pop` (`MojoGrimoire.Interp.listMethodOn`), as the
standard library's `List` runs them (#427).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether two elements of a list are equal, as the `__eq__` of their type
says: `Int`s and `Bool`s by value, and lists element by element
(`binary`). -/
def elementsEqual (a b : Value) : EvalM Bool := do
  match ← binary .eq a b with
  | .bool r => pure r
  | _ => stuck "elements that do not compare"

/-- Calls the method `m` of the list at `r` with the values `vs` of its
arguments, and destroys with `drop` the elements that it takes out of the
list. `insert` puts its element before the one at its index, which may
also be the length, and fails at any other index, a negative one
included; `clear` empties the list, then destroys its elements in order;
`reverse` reverses their order; `__len__` gives the length, `__bool__`
whether the list holds an element, `count` how many of its elements equal
its argument, and `__contains__` whether one does, comparing them in
order. The other methods are `listMethodOn`'s. -/
def listMethodRun (drop : Value → EvalM Unit) (r : Ref) (m : Name) (vs : List Value) :
    EvalM Result := do
  let elements : EvalM (List Value) := do
    let .list es ← readRef r (elements := false) | stuck s!"{m} on a value that is not a list"
    pure es
  match m, vs with
  | "insert", [k, v] => do
    let es ← elements
    let i ← asInt k
    unless 0 ≤ i && i ≤ es.length do fail .indexOutOfBounds
    writeRef r (.list (es.insertIdx i.toNat v.narrow))
    pure (.value .none)
  | "clear", [] => do
    let es ← elements
    writeRef r (.list [])
    for e in es do drop e
    pure (.value .none)
  | "reverse", [] => do
    writeRef r (.list (← elements).reverse)
    pure (.value .none)
  | "__len__", [] => do pure (.value (.int (← elements).length))
  | "__bool__", [] => do pure (.value (.bool !(← elements).isEmpty))
  | "count", [v] => do
    let mut n : Nat := 0
    for e in ← elements do
      if ← elementsEqual (← readValue e) v.narrow then n := n + 1
    pure (.value (.int n))
  | "__contains__", [v] => do
    for e in ← elements do
      if ← elementsEqual (← readValue e) v.narrow then return .value (.bool true)
    pure (.value (.bool false))
  | m, vs => listMethodOn r m vs

end MojoGrimoire.Interp
