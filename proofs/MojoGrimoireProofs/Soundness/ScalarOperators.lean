import MojoGrimoire.Check.Operators
import MojoGrimoire.Interp.Machine

/-!
Scalar operators preserve the types assigned by the checker. The arithmetic
and comparison cases use the interpreter's actual operations, including
wrapping integer arithmetic and the order on booleans. Short-circuiting
operators test the truth of their left operand themselves
(`MojoGrimoire.Soundness.ScalarOrder`).
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An initialized scalar value at its declared Mojo type. -/
inductive ScalarValue : Ty → Value → Prop where
  | int (n : Int) : ScalarValue .int (.int n)
  | intLit (n : Int) : ScalarValue .int (.intLit n)
  | bool (b : Bool) : ScalarValue .bool (.bool b)

/-- A value of the type `t`: `None` for the type `None`, or a complete
scalar. A call gives one back. -/
def ValueOf (t : Ty) (v : Value) : Prop := v = .none ∧ t = .noneType ∨ ScalarValue t v

/-- An integer scalar is an `Int`, or a literal that has not yet become
one. -/
theorem ScalarValue.int_cases {v : Value} (h : ScalarValue .int v) :
    ∃ k, v = .int k ∨ v = .intLit k := by
  cases h with
  | int k => exact ⟨k, .inl rfl⟩
  | intLit k => exact ⟨k, .inr rfl⟩

/-- A scalar value stays one of its type when its integer literals narrow. -/
theorem ScalarValue.narrow {t : Ty} {v : Value} (h : ScalarValue t v) :
    ScalarValue t v.narrow := by
  cases h with
  | int n => exact .int n
  | intLit n => exact .int (wrap n)
  | bool b => exact .bool b

/-- A value of a type stays one of its type when its integer literals
narrow. -/
theorem ValueOf.narrow {t : Ty} {v : Value} (h : ValueOf t v) : ValueOf t v.narrow := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr h.narrow

/-- A complete scalar is a value of its type. -/
theorem ScalarValue.valueOf {t : Ty} {v : Value} (h : ScalarValue t v) : ValueOf t v := .inr h

/-- A value of a scalar type is a complete scalar. -/
theorem ValueOf.scalar {t : Ty} {v : Value} (h : ValueOf t v) (scalar : t = .int ∨ t = .bool) :
    ScalarValue t v := by
  rcases h with ⟨-, rfl⟩ | h
  · rcases scalar with h | h <;> cases h
  · exact h

/-- An accepted unary operation on a scalar returns a value of its checked type. -/
theorem scalarUnary {op : UnOp} {t result : Ty} {v : Value}
    (hv : ScalarValue t v) (checked : unaryTy op t = .ok result) :
    ∃ w, ScalarValue result w ∧ unary op v = pure w := by
  cases hv <;> cases op <;> first
    | cases checked <;> exact ⟨_, .intLit _, rfl⟩
    | cases checked <;> exact ⟨_, .int _, rfl⟩
    | cases checked <;> exact ⟨_, .bool _, rfl⟩

/-- Arithmetic and comparison of well-typed scalars return a scalar of the
checked result type and preserve the machine. The evaluator handles
`and` and `or` separately to short-circuit the second operand. -/
theorem scalarBinary {op : BinOp} {ta tb result : Ty} {a b : Value}
    (ha : ScalarValue ta a) (hb : ScalarValue tb b)
    (arithOrComparison : op ≠ .and ∧ op ≠ .or)
    (checked : binaryTy op ta tb = .ok result) :
    ∃ w, ScalarValue result w ∧ binary op a b = pure w := by
  cases ha <;> cases hb <;> cases op <;> first
    | exact (arithOrComparison.1 rfl).elim
    | exact (arithOrComparison.2 rfl).elim
    | cases checked <;> exact ⟨_, .intLit _, rfl⟩
    | cases checked <;> exact ⟨_, .int _, rfl⟩
    | cases checked <;> exact ⟨_, .bool _, rfl⟩

end MojoGrimoire.Soundness
