import MojoGrimoire.Interp.Prepare

/-!
The methods of a list that change its elements in place or read them,
beyond `append` and `pop` (`MojoGrimoire.Interp.listMethodOn`), as the
standard library's `List` runs them (#427).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether two elements of a list are equal, as the `__eq__` of their type
says: `Int`s and `Bool`s by value, and arrays and lists element by
element (`binary`). -/
def elementsEqual (a b : Value) : EvalM Bool := do
  asBool (← binary .eq a b)

/-- The values of the arguments `args` of the list method `m`. The element
that `count` and `__contains__` take `read` is read as a comparison method
reads its argument, so a transfer $`p\hat{}` borrows $`p`
(`readMethodArg`); the other arguments are evaluated. -/
def listArgs (locate : Place → EvalM Ref) (eval : Expr → EvalM Value) (m : Name)
    (args : List Expr) : EvalM (List Value) :=
  if m == "count" || m == "__contains__" then args.mapM (readMethodArg locate eval)
  else args.mapM eval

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
    let i ← position (es.length + 1) (← asInt k)
    writeRef r (.list (es.insertIdx i v.narrow))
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
    let w := v.narrow
    let same ← (← elements).filterM fun e => do elementsEqual (← readValue e) w
    pure (.value (.int same.length))
  | "__contains__", [v] => do
    let w := v.narrow
    pure (.value (.bool (← (← elements).anyM fun e => do elementsEqual (← readValue e) w)))
  | m, vs => listMethodOn r m vs

end MojoGrimoire.Interp
