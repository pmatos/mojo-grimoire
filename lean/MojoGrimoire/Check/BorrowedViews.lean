import MojoGrimoire.Check.OperandTy
import MojoGrimoire.Check.ShownSteps

/-!
The accesses that views among the operands of an operation that borrows them make
(#1225).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether what the operand `e` is taken from is a view whose type says that it only
reads its elements. -/
def fromReading (prog : Program) (e : Expr) : CheckM Bool := do
  let .method p _ _ := e | return false
  pure ((← operandTy prog (.place p)) matches some (.listIter _ (.view .reading)))

/-- The location that the operand `e` reads, for an operation that borrows
its operands. A view counts as an access of what it shows, and as one that
changes it when it can change its elements, or its caller may let it (`mayShowChange`), whatever the operation does.
No other operand is a changing access. -/
def borrowedLoc (prog : Program) (e : Expr) : CheckM (Option PassedLoc) := do
  let some (o :: os, changes) ← locOf prog e | return none
  let t ← operandTy prog e
  let vars := (← get).vars
  let reading ← fromReading prog e
  let shapes ← refShapes prog e
  let shapes ← if t.any isView then viewShapes prog e shapes else pure shapes
  pure (some
    { conv := (t.map fun t =>
        viewConv ⟨.read, "", t⟩ (if reading then changes else mayShowChange vars (o :: os) changes)).getD .read
      place := o
      places := if shapes.isEmpty then o :: os else shapes.map fun _ => o
      shapes := shapes.map some })

/-- Rejects two operands among `es`, one of them a view that can change what
the other one reads. -/
def checkViewAccess (prog : Program) (es : List Expr) : CheckM Unit := do
  if ← es.anyM fun e => do pure ((← operandTy prog e).any isView) then
    checkExclusive ((← es.mapM (borrowedLoc prog)).filterMap id)

end MojoGrimoire.Check
