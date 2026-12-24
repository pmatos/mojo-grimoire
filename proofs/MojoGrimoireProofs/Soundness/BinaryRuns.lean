import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.ScalarOperators

/-!
What an arithmetic or comparison operator gives of two scalars of accepted
types: a scalar of the checked type, or an end that soundness permits. The
model leaves open what some divisions and shifts give, and a negative
exponent is an error.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A run that stops at once, neither stuck nor by a `return`, meets every
postcondition. -/
theorem RunsAs.outside {α : Type} (why : String) (m : Machine) (post : α → Machine → Prop) :
    RunsAs (throw (.outside why)) m post := fun _ _ => ⟨trivial, nofun⟩

/-- What an operation on two `Int`s, any but `@`, which numbers lack, gives: a
number, or an end that soundness permits. A division whose result the model leaves open ends
outside the model, and a negative exponent with an error. -/
theorem intOperation_runs {op : BinOp} (arithmetic : computes op = true) (notMat : op ≠ .matMul) (x y : Int) (constant : Unit → Bool)
    (m : Machine) :
    RunsAs (Interp.scalarBinary op (.ofInt .int x) (.ofInt .int y) constant) m (fun _ s => s = m) := by
  have evaluated : ∀ o : IntOp, RunsAs (match o.eval (.ofInt .int x) (.ofInt .int y) with
      | .ok r => (pure r : EvalM ScalarInt)
      | .error .negativeExponent => fail .negativePower
      | .error .shiftOutsideWidth => throw (.outside "a shift by a count outside the width of its type")
      | .error .mixedKinds => stuck "operands of two number types") m (fun _ s => s = m) := by
    intro o
    split
    · exact RunsAs.pure rfl
    · exact fun _ _ => ⟨trivial, nofun⟩
    · exact fun _ _ => ⟨trivial, nofun⟩
    · rename_i mixed
      exfalso
      cases o <;> simp [IntOp.eval, IntOp.accepts, IntOp.operands, IntOperand.common, ScalarInt.ofInt] at mixed <;>
        first | cases mixed; done | (split at mixed <;> cases mixed)
  unfold Interp.scalarBinary
  cases op
  case add => exact evaluated .add
  case sub => exact evaluated .sub
  case mul => exact evaluated .mul
  case pow => exact evaluated .pow
  case bitAnd => exact evaluated .bitAnd
  case bitOr => exact evaluated .bitOr
  case bitXor => exact evaluated .bitXor
  case shiftLeft => exact evaluated .shiftLeft
  case shiftRight => exact evaluated .shiftRight
  case floorDiv =>
    dsimp only [divisionOf]
    split
    · exact evaluated .floorDiv
    · exact fun _ _ => ⟨trivial, nofun⟩
  case mod =>
    dsimp only [divisionOf]
    split
    · exact evaluated .mod
    · exact fun _ _ => ⟨trivial, nofun⟩
  case div =>
    dsimp only [divisionOf]
    split
    · exact RunsAs.pure rfl
    · exact fun _ _ => ⟨trivial, nofun⟩
  case matMul => exact absurd rfl notMat
  all_goals cases arithmetic

/-- An operation that computes on two integer literals gives a literal, or
ends outside the model. -/
theorem literalBinary_runs (op : BinOp) (x y : Int) (m : Machine) :
    RunsAs (literalBinary op x y) m (fun w s => ScalarValue .int w ∧ s = m) := by
  unfold literalBinary
  split
  · exact RunsAs.pure ⟨.intLit _, rfl⟩
  all_goals exact fun _ _ => ⟨trivial, nofun⟩

/-- An operation that computes on two `Int`s gives an `Int`, or ends in a
way that soundness permits. -/
theorem intBinary_runs {op : BinOp} (arithmetic : computes op = true) (notMat : op ≠ .matMul) (x y : Int) (constant : Unit → Bool)
    (m : Machine) : RunsAs (intBinary op x y constant) m (fun w s => ScalarValue .int w ∧ s = m) := by
  unfold intBinary
  split
  · exact RunsAs.pure ⟨.int _, rfl⟩
  · exact RunsAs.pure ⟨.int _, rfl⟩
  · exact RunsAs.pure ⟨.int _, rfl⟩
  · exact (intOperation_runs arithmetic notMat x y constant m).bind fun _ _ same => RunsAs.pure ⟨.int _, same⟩

/-- Arithmetic and comparison of well-typed scalars return a scalar of the
checked result type and preserve the machine, or stop for a reason that
soundness permits. The evaluator handles `and` and `or` separately to
short-circuit the second operand. -/
theorem scalarBinary {op : BinOp} {ta tb result : Ty} {a b : Value} (constant : Unit → Bool)
    (ha : ScalarValue ta a) (hb : ScalarValue tb b)
    (arithOrComparison : op ≠ .and ∧ op ≠ .or) (notMat : op ≠ .matMul)
    (checked : binaryTy op ta tb = .ok result) (m : Machine) :
    RunsAs (binary op a b constant) m (fun w s => ScalarValue result w ∧ s = m) := by
  obtain ⟨notAnd, notOr⟩ := arithOrComparison
  by_cases arithmetic : computes op = true
  · unfold binary
    rw [ite_eq_left arithmetic]
    cases ha <;> cases hb
    case int.bool | intLit.bool | bool.int | bool.intLit =>
      cases op <;> first | cases arithmetic; done | cases checked
    case int.int | int.intLit | intLit.int =>
      have number : result = .int := by
        cases op <;> first | cases arithmetic; done | (cases checked; rfl)
      subst number
      exact intBinary_runs arithmetic notMat _ _ constant m
    case intLit.intLit =>
      have number : result = .int := by
        cases op <;> first | cases arithmetic; done | (cases checked; rfl)
      subst number
      exact literalBinary_runs op _ _ m
    case bool.bool =>
      cases op <;> first
        | cases arithmetic; done
        | cases checked; done
        | (cases checked; exact RunsAs.pure ⟨.bool _, rfl⟩)
  · have compared : result = .bool := by
      cases op <;> first
        | exact absurd rfl arithmetic
        | exact absurd rfl notAnd
        | exact absurd rfl notOr
        | (cases ha <;> cases hb <;> first | cases checked; rfl | cases checked)
    subst compared
    cases op <;> first
      | exact absurd rfl arithmetic
      | exact absurd rfl notAnd
      | exact absurd rfl notOr
      | (cases ha <;> cases hb <;> first
          | cases checked; done
          | (show RunsAs (Pure.pure (Value.bool _)) m _; exact RunsAs.pure ⟨.bool _, rfl⟩)
          | (simp only [binary, computes, compares, Value.toInt, Value.order, ordered, Option.bind_some]
             exact RunsAs.pure (a := Value.bool _) ⟨.bool _, rfl⟩))

end MojoGrimoire.Soundness
