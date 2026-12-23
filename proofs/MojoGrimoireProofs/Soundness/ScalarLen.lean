import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.StructEval

/-!
The standard library's `len`, called when the program declares no
function of that name, on an argument that reads an `Int`, a SIMD vector
of width one, or a list (`lenOf`). A place passed to it is read at its location;
any other argument is evaluated, with the effects of the calls in it,
and its value, a scalar, is destroyed, which changes nothing. The call
gives `1` of an `Int` and the length of a list, and nothing when it is a
statement.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The length that the standard library's `len` gives of a value: `1` of
an `Int`, a SIMD vector of width one, and the number of its elements of a
list. -/
def lenOf : Value → Option Nat
  | .int _ | .intLit _ => some 1
  | .list es _ => some es.length
  | _ => none

/-- The standard library's `len` of a value that has a length gives that
length: the evaluation that gives the value, then `lenOf`, as an `Int`. -/
theorem lenOf_executes {fields : List Ref} {prog : Program} {env : Env} {m : Machine} {fuel : Nat} {a : Expr}
    {P : Value → Prop}
    (length : ∀ v, P v → ∃ k, lenOf v = some k)
    (arg : Executes (evalListArg prog fuel env a (elements := false)) m
      (fun v store => P v ∧ OverwritesAt fields env m.store store)) :
    Executes (Interp.lenOf (evalListArg prog fuel env a (elements := false))) m
      (fun v store => (∃ w k, P w ∧ lenOf w = some k ∧ v = .int k) ∧
        OverwritesAt fields env m.store store) := by
  apply Executes.bind arg
  rintro w s0 ⟨hw, e0⟩
  obtain ⟨k, hk⟩ := length w hw
  cases w <;> cases hk <;> exact Executes.pure ⟨⟨_, _, hw, rfl, rfl⟩, e0⟩

/-- An `Int` has the length `1`. -/
theorem lenOf_int : ∀ v : Value, (∃ n, v = .int n ∨ v = .intLit n) → ∃ k, lenOf v = some k := by
  rintro _ ⟨n, rfl | rfl⟩ <;> exact ⟨1, rfl⟩

end MojoGrimoire.Soundness
