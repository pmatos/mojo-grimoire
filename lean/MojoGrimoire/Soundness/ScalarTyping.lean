import MojoGrimoire.Soundness.Frame
import MojoGrimoire.Soundness.ScalarOperators

/-!
The scalar expression typing rules describe the operand and result types
used in the soundness proof. The variable rule uses the executable
checker’s lookup and initialization predicate. The operator rules use
its unary and binary type functions. Where the checker validates
ownership, a variable must be initialized; in unreachable code or in the
type phase it need not be, and the same rules give only the types.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An expression whose operands type-check in the scalar context. Each
variable it reads is initialized when `strict` holds. -/
inductive ScalarTypedAs (strict : Prop) (vars : List VarState) : Expr → Ty → Prop where
  | int (n : Int) : ScalarTypedAs strict vars (.int n) .int
  | bool (b : Bool) : ScalarTypedAs strict vars (.bool b) .bool
  | var {x v} (found : vars.find? (·.name == x) = some v)
      (scalar : v.ty = .int ∨ v.ty = .bool) (init : strict → initialized v.uninit [] = true) :
      ScalarTypedAs strict vars (.place (.var x)) v.ty
  | unary {op a ta t} (arg : ScalarTypedAs strict vars a ta) (checked : unaryTy op ta = .ok t) :
      ScalarTypedAs strict vars (.unary op a) t
  | binary {op a b ta tb t} (left : ScalarTypedAs strict vars a ta)
      (right : ScalarTypedAs strict vars b tb)
      (checked : binaryTy op ta tb = .ok t) : ScalarTypedAs strict vars (.binary op a b) t

/-- An expression whose operands type-check, and whose variables are
initialized, in the scalar context. -/
abbrev ScalarTyped (vars : List VarState) : Expr → Ty → Prop := ScalarTypedAs True vars

/-- Where its condition holds, a derivation initializes every variable it reads. -/
theorem ScalarTypedAs.strict {P : Prop} {vars e t} (h : P) (typed : ScalarTypedAs P vars e t) :
    ScalarTyped vars e t := by
  induction typed with
  | int n => exact .int n
  | bool b => exact .bool b
  | var found scalar init => exact .var found scalar fun _ => init h
  | unary _ checked ih => exact .unary ih checked
  | binary _ _ checked ih1 ih2 => exact .binary ih1 ih2 checked

/-- Every derivation in the scalar grammar has a scalar result type. -/
theorem ScalarTypedAs.scalar {strict vars e t} (h : ScalarTypedAs strict vars e t) :
    t = .int ∨ t = .bool := by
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
