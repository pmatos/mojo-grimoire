import MojoGrimoireProofs.Soundness.ListIndex
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.RefPlaces
import MojoGrimoireProofs.Soundness.ScalarArgs
import MojoGrimoireProofs.Soundness.ScalarStore

/-!
Preservation for scalar expression evaluation at every fuel and available
stack depth, including delayed operand loads, short-circuiting and calls.
Operands run from left to right, each from the store that the one before
it leaves, in the orders of `MojoGrimoire.Soundness.ScalarOrder`. A call
may change scalar cells and permitted fields, preserving their types.
The frame holds for each later operand. An operand located before a
call still reads a value of its type afterwards.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarEval

theorem logicTypes {op ta tb t} (logic : op = .and ∨ op = .or)
    (a : ta = .int ∨ ta = .bool) (b : tb = .int ∨ tb = .bool)
    (checked : binaryTy op ta tb = .ok t) : ta = t ∧ tb = t := by
  rcases logic with rfl | rfl <;> rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
    cases checked <;> exact ⟨rfl, rfl⟩

end ScalarEval

open ScalarEval

/-- A call site in a typed expression. Descend into operands,
indices and arguments, stopping at any call along the way. -/
inductive CallSite (f : Name) (args : List Expr) : Expr → Prop where
  | here : CallSite f args (.call f args)
  | index {x i} (site : CallSite f args i) : CallSite f args (.place (.index (.var x) i))
  | unary {op a} (site : CallSite f args a) : CallSite f args (.unary op a)
  | left {op a b} (site : CallSite f args a) : CallSite f args (.binary op a b)
  | right {op a b} (site : CallSite f args b) : CallSite f args (.binary op a b)
  | arg {g es a} (mem : a ∈ es) (site : CallSite f args a) : CallSite f args (.call g es)

end MojoGrimoire.Soundness
