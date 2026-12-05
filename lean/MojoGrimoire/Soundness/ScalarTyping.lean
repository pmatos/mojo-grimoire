import MojoGrimoire.Soundness.Frame
import MojoGrimoire.Soundness.ScalarProgram
import MojoGrimoire.Soundness.ScalarOperators

/-!
The scalar expression typing rules describe the operand and result types
used in the soundness proof. The variable rule uses the executable
checker’s lookup and initialization predicate. The operator rules use
its unary and binary type functions. A call with no arguments has the
result type of the function it runs, which may be `None`; the operators
take only scalars. Where the checker validates
ownership, a variable must be initialized; in unreachable code or in the
type phase it need not be, and the same rules give only the types.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A type that a value of the scalar fragment has: `Int`, `Bool`, or
`None`, which only a call gives. -/
def ValueTy (t : Ty) : Prop := t = .int ∨ t = .bool ∨ t = .noneType

/-- A scalar type is a value type. -/
theorem ValueTy.ofScalar {t : Ty} (h : t = .int ∨ t = .bool) : ValueTy t :=
  h.elim .inl fun h => .inr (.inl h)

/-- An expression whose operands type-check in the scalar context of the
program `prog`. Each variable it reads is initialized when `strict` holds.
A call with no arguments has its function's result type, and no variable
hides the function. -/
inductive ScalarTypedAs (prog : Program) (strict : Prop) (vars : List VarState) : Expr → Ty → Prop where
  | int (n : Int) : ScalarTypedAs prog strict vars (.int n) .int
  | bool (b : Bool) : ScalarTypedAs prog strict vars (.bool b) .bool
  | var {x v} (found : vars.find? (·.name == x) = some v)
      (scalar : v.ty = .int ∨ v.ty = .bool) (init : strict → initialized v.uninit [] = true) :
      ScalarTypedAs prog strict vars (.place (.var x)) v.ty
  | call {f fd} (callee : ScalarCallee prog f fd) (unbound : vars.find? (·.name == f) = none)
      (result : ValueTy fd.result) : ScalarTypedAs prog strict vars (.call f []) fd.result
  | unary {op a ta t} (arg : ScalarTypedAs prog strict vars a ta) (checked : unaryTy op ta = .ok t) :
      ScalarTypedAs prog strict vars (.unary op a) t
  | binary {op a b ta tb t} (left : ScalarTypedAs prog strict vars a ta)
      (right : ScalarTypedAs prog strict vars b tb)
      (checked : binaryTy op ta tb = .ok t) : ScalarTypedAs prog strict vars (.binary op a b) t

/-- An expression whose operands type-check, and whose variables are
initialized, in the scalar context. -/
abbrev ScalarTyped (prog : Program) (vars : List VarState) : Expr → Ty → Prop :=
  ScalarTypedAs prog True vars

/-- Where its condition holds, a derivation initializes every variable it reads. -/
theorem ScalarTypedAs.strict {P : Prop} {prog vars e t} (h : P) (typed : ScalarTypedAs prog P vars e t) :
    ScalarTyped prog vars e t := by
  induction typed with
  | int n => exact .int n
  | bool b => exact .bool b
  | var found scalar init => exact .var found scalar fun _ => init h
  | call callee unbound result => exact .call callee unbound result
  | unary _ checked ih => exact .unary ih checked
  | binary _ _ checked ih1 ih2 => exact .binary ih1 ih2 checked

/-- A unary operator takes only a scalar. -/
theorem unaryTy_scalar {op : UnOp} {ta t : Ty} (value : ValueTy ta) (checked : unaryTy op ta = .ok t) :
    ta = .int ∨ ta = .bool := by
  rcases value with h | h | h
  · exact .inl h
  · exact .inr h
  · subst h; cases op <;> cases checked

/-- A binary operator takes only scalars. -/
theorem binaryTy_scalar {op : BinOp} {ta tb t : Ty} (a : ValueTy ta) (b : ValueTy tb)
    (checked : binaryTy op ta tb = .ok t) :
    (ta = .int ∨ ta = .bool) ∧ (tb = .int ∨ tb = .bool) := by
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> cases op <;>
    first | (simp; done) | cases checked | simp [binaryTy] at checked

/-- A unary operator gives a scalar. -/
theorem unaryTy_result {op : UnOp} {ta t : Ty} (checked : unaryTy op ta = .ok t) :
    t = .int ∨ t = .bool := by
  cases op <;> simp only [unaryTy] at checked <;> split at checked <;> cases checked <;> simp

/-- A binary operator on scalars gives a scalar. -/
theorem binaryTy_result {op : BinOp} {ta tb t : Ty} (a : ta = .int ∨ ta = .bool)
    (b : tb = .int ∨ tb = .bool) (checked : binaryTy op ta tb = .ok t) : t = .int ∨ t = .bool := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> cases op <;> cases checked <;> simp

/-- Every derivation in the scalar grammar gives a value type. -/
theorem ScalarTypedAs.valueTy {prog strict vars e t} (h : ScalarTypedAs prog strict vars e t) :
    ValueTy t := by
  induction h with
  | int => exact .inl rfl
  | bool => exact .inr (.inl rfl)
  | var _ t _ => rcases t with h | h <;> simp [ValueTy, h]
  | call _ _ result => exact result
  | unary arg checked ih =>
    rcases unaryTy_result checked with h | h <;> simp [ValueTy, h]
  | binary left right checked ha hb =>
    obtain ⟨sa, sb⟩ := binaryTy_scalar ha hb checked
    rcases binaryTy_result sa sb checked with h | h <;> simp [ValueTy, h]

/-- A value type has a value. -/
theorem valueInhabited {t : Ty} (value : ValueTy t) : ∃ w, ValueOf t w := by
  rcases value with rfl | rfl | rfl
  · exact ⟨_, .inr (.int 0)⟩
  · exact ⟨_, .inr (.bool false)⟩
  · exact ⟨_, .inl ⟨rfl, rfl⟩⟩

/-- A scalar type has a complete value. -/
theorem scalarInhabited {t : Ty} (scalar : t = .int ∨ t = .bool) : ∃ w, ScalarValue t w := by
  rcases scalar with rfl | rfl
  · exact ⟨_, .int 0⟩
  · exact ⟨_, .bool false⟩

end MojoGrimoire.Soundness
