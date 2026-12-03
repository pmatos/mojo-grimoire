import MojoGrimoire.Soundness.Frame
import MojoGrimoire.Soundness.ScalarOperators

/-!
The expression typing facts that the scalar soundness proof extracts
from the successful type and flow checks. Their variable rule uses the same lookup
and initialization predicate as the executable checker. The operator
rules use its unary and binary type functions.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An expression whose operands type-check in the scalar context. -/
inductive ScalarTyped (vars : List VarState) : Expr → Ty → Prop where
  | int (n : Int) : ScalarTyped vars (.int n) .int
  | bool (b : Bool) : ScalarTyped vars (.bool b) .bool
  | var {x v} (found : vars.find? (·.name == x) = some v)
      (scalar : v.ty = .int ∨ v.ty = .bool) (init : initialized v.uninit [] = true) :
      ScalarTyped vars (.place (.var x)) v.ty
  | unary {op a ta t} (arg : ScalarTyped vars a ta) (checked : unaryTy op ta = .ok t) :
      ScalarTyped vars (.unary op a) t
  | binary {op a b ta tb t} (left : ScalarTyped vars a ta) (right : ScalarTyped vars b tb)
      (checked : binaryTy op ta tb = .ok t) : ScalarTyped vars (.binary op a b) t

/-- Every derivation in the scalar grammar has a scalar result type. -/
theorem ScalarTyped.scalar {vars e t} (h : ScalarTyped vars e t) : t = .int ∨ t = .bool := by
  induction h with
  | int => exact .inl rfl
  | bool => exact .inr rfl
  | var _ t _ => exact t
  | unary arg checked ih =>
    rename_i op a ta result
    rcases ih with rfl | rfl <;> cases op <;> cases checked <;> simp
  | binary left right checked ha hb =>
    rename_i op a b ta tb result
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases op <;> cases checked <;> simp

/-- A scalar type has a complete value. -/
theorem scalarInhabited {t : Ty} (scalar : t = .int ∨ t = .bool) : ∃ w, ScalarValue t w := by
  rcases scalar with rfl | rfl
  · exact ⟨_, .int 0⟩
  · exact ⟨_, .bool false⟩

end MojoGrimoire.Soundness
