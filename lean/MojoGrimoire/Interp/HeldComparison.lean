import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Interp.Args
import MojoGrimoire.Interp.PointerTarget

/-!
The comparison of two lists or arrays whose elements compare themselves
(`holdsCompared`): views of a text (#1820) and pointers (#1822).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The comparison that the method `m` of a value of the type `t` makes, with that type, when `t` is
one of lists or arrays whose elements compare themselves. -/
def heldComparison? (t : Option Ty) (m : Name) : Option (Ty × BinOp) := do
  let t ← t
  let op ← BinOp.ofMethod m
  guard (holdsCompared t && (op == .eq || op == .ne) || ordersPointers t && Check.compares op)
  pure (t, op)

/-- The value `v` of the type `t` with the address of each pointer in the arrays that it consists of in the place
of that pointer. -/
def addressed : Ty → Value → EvalM Value
  | .listIter u (.pointer ..), .pointer p => do pure (.int (← p.number u))
  | .array t _, .list es cap => do pure (.list (.ofList (← es.toList.mapM (addressed t))) cap)
  | _, v => pure v

/-- What the comparison `op` gives for the values `x` and `y` of the type `t`: `equal` finds equal ones, and
arrays of pointers are ordered as the addresses are. -/
def heldComparison (equal : Bool → Ty → Side → Side → EvalM Bool) (t : Ty) (op : BinOp) (x y : Side) :
    EvalM Value := do
  if op == .eq || op == .ne then return .bool ((← equal true t x y) == (op == .eq))
  binary op (← addressed t x.2) (← addressed t y.2)

end MojoGrimoire.Interp
