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
