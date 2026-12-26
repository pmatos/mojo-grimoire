import MojoGrimoire.Check.Ref

/-!
What the assignment of a view to a variable changes (#1225).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The places of the shapes `shapes` as the type of a view names them: the
indices are not told apart, and what a function returns a reference to is
named by the origin that the function declares, not by the part of it that
the reference points to. -/
def namedOrigin (shapes : List Shape) : List Shape :=
  (shapes.map fun (x, ss) => (x, (inPlace ss).filter fun
    | .part y => y == refPart
    | _ => true)).eraseDups

/-- Checks the assignment of the value `e` to the view `v`, which makes `v`
show other elements and writes none. The new view must have the type of
`v`, and it must be able to change its elements if `v` can. It may name fewer
places than `v` (`namedOrigin`), unless it is converted: a list is
(`convertedSlice`), and so is a view that can change its elements where `v`
only reads. The variable is then valid again, whatever became of the elements
that it showed. -/
def assignView (prog : Program) (v : VarState) (e : Expr) : CheckM Unit := do
  let .alias _ old changes _ := v.access | throw (.immutablePlace (.var v.name))
  unless v.assignableView do throw (.immutablePlace (.var v.name))
  let t ← checkExprAs prog true e
  expect v.ty t
  let some (_, m) ← locOf prog e | throw (.typeMismatch v.ty t)
  let new ← viewShapes prog e (← refShapes prog e)
  let (names, may) := (namedOrigin new, namedOrigin old)
  let listed : Bool := match e with
    | .method _ m _ => m == convertedSlice.name
    | _ => false
  -- Only a view has conversions, not a list of views.
  let reads : Bool := !changes && v.ty matches .listIter ..
  let converted := listed || m && reads
  unless names.all may.contains && (!converted || may.all names.contains) && (m || !changes) do
    -- A view that only reads can be made from any view, and any view from a list that may change,
    -- but nothing shows that the origin is the one needed. Nor is it that which a caller gives.
    let given := old.all (·.1 == v.name)
    let unproven := if listed then m || reads && !given else reads || given
    throw (if unproven then .unprovenConstraint "__init__" else .typeMismatch v.ty t)
  setVar { v with uninit := [], moved := [] }
  modify fun s => { s with stale := s.stale.erase v.name }

end MojoGrimoire.Check
