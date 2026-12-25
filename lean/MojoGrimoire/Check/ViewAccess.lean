import MojoGrimoire.Check.Ref

/-!
What the assignment of a view to a variable changes (#1225).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Checks the assignment of the value `e` to the view `v`, which makes `v`
show other elements and writes none. The new view must have the type of
`v`, its origin included, whose indices are not told apart, and it must be
able to change its elements if `v` can. The variable is then valid again,
whatever became of the elements that it showed. -/
def assignView (prog : Program) (v : VarState) (e : Expr) : CheckM Unit := do
  let .alias _ old changes _ := v.access | throw (.immutablePlace (.var v.name))
  unless v.assignableView do throw (.immutablePlace (.var v.name))
  let t ← checkExprAs prog true e
  expect v.ty t
  let some (_, m) ← locOf prog e | throw (.typeMismatch v.ty t)
  let new ← viewShapes prog e (← refShapes prog e)
  let shown (shapes : List Shape) := (shapes.map fun s => (s.1, inPlace s.2)).eraseDups
  unless shown new == shown old && (m || !changes) do
    -- Nothing shows that another view has the origin that a caller gives. A list, whose view
    -- is the slice of the whole, does not convert to it.
    let whole : Bool := match e with
      | .method _ m [] => m == Slice.name ⟨.absent, .absent, .absent⟩
      | _ => false
    throw (if old.all (·.1 == v.name) && !whole then .unprovenConstraint "__init__" else .typeMismatch v.ty t)
  setVar { v with uninit := [], moved := [] }
  modify fun s => { s with stale := s.stale.erase v.name }

end MojoGrimoire.Check
