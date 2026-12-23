import MojoGrimoire.Check.Ref

/-!
What a view does to the places it is taken from (#1225): which accesses the
views among the operands of an operation make, and what the assignment of a
view to a variable changes.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The location that the operand `e` reads, for an operation that borrows
its operands. A view counts as an access of what it shows, and as one that
changes it when it can change its elements, whatever the operation does.
No other operand is a changing access. -/
def borrowedLoc (prog : Program) (e : Expr) : CheckM (Option PassedLoc) := do
  let some (o :: os, changes) ← locOf prog e | return none
  let t ← operandTy prog e
  let shapes ← refShapes prog e
  let shapes ← if t.any isView then viewShapes prog e shapes else pure shapes
  pure (some
    { conv := if t.any isView && changes then .mutable else .read
      place := o
      places := if shapes.isEmpty then o :: os else shapes.map fun _ => o
      shapes := shapes.map some })

/-- Rejects two operands among `es` that hold pointers to one place, one of
which may change it: `print(p, p)` passes two (#1822). -/
def checkPointerAccess (prog : Program) (es : List Expr) : CheckM Unit := do
  let env := scopeOrigins (← get).vars
  let held := es.flatMap fun e => ((exprTyAt prog env e).map pointedParts).getD []
  if held.length < 2 then return
  checkExclusive (← held.mapM fun (k, p) => do
    pure { conv := if k == .changing then .mutable else .read, place := p.place, places := [p.place],
           shapes := [← placeShape prog p.place] })

/-- Rejects two operands among `es`, one of them a view that can change what
the other one reads. -/
def checkViewAccess (prog : Program) (es : List Expr) : CheckM Unit := do
  if ← es.anyM fun e => do pure ((← operandTy prog e).any isView) then
    checkExclusive ((← es.mapM (borrowedLoc prog)).filterMap id)

/-- Checks the assignment of the value `e` to the view `v`, which makes `v`
show other elements and writes none. The new view must have the type of
`v`, its origin included, whose indices are not told apart, and it must be
able to change its elements if `v` can. The variable is then valid again,
whatever became of the elements that it showed. -/
def assignView (prog : Program) (v : VarState) (e : Expr) : CheckM Unit := do
  let .alias _ old changes _ := v.access | throw (.immutablePlace (.var v.name))
  if old == [(v.name, [])] then throw (.immutablePlace (.var v.name))
  let t ← checkExprAs prog true e
  expect v.ty t
  let some (_, m) ← locOf prog e | throw (.typeMismatch v.ty t)
  let new ← viewShapes prog e (← refShapes prog e)
  unless new.map (fun s => (s.1, inPlace s.2)) == old.map (fun s => (s.1, inPlace s.2)) &&
      (m || !changes) do
    throw (.typeMismatch v.ty t)
  setVar { v with uninit := [], moved := [] }
  modify fun s => { s with stale := s.stale.erase v.name }

end MojoGrimoire.Check
