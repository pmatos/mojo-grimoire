import MojoGrimoireProofs.Soundness.StructConstruct

/-!
Fieldwise construction in the value of an initializer assignment. Each
argument and its later load are read-only in the same machine, so the
receiver may still have blank fields when the construction is evaluated.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Evaluating the arguments of a fieldwise construction leaves one
readable operand per field, in order, and preserves the machine. -/
theorem initializerOperands {prog : Program} {n : Nat} {env : Env} {m : Machine} :
    ∀ (args : List Expr) (tys : List Ty), args.length = tys.length →
      (∀ a t, (a, t) ∈ args.zip tys → ∃ o v, ReadOnly (evalOperand prog n env a) m o ∧
        ReadOnly (loadOperand prog n env o) m v ∧ WholeValue prog t v) →
      Gives (args.mapM (evalOperand prog n env)) m (fun os => os.length = tys.length ∧
        ∀ p ∈ os.zip tys, ∃ v, WholeValue prog p.2 v ∧ ReadOnly (loadOperand prog n env p.1) m v)
  | [], [], _, _ => Gives.pure m ⟨rfl, by simp⟩
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by simp at len
  | a :: args, t :: tys, len, each => by
    obtain ⟨o, v, eval, load, whole⟩ := each a t (.head _)
    obtain ⟨os, ⟨size, later⟩, rest⟩ := initializerOperands args tys (by simpa using len)
      (fun b u mem => each b u (.tail _ mem))
    rw [List.mapM_cons]
    refine ⟨o :: os, ⟨by simp [size], fun p hp => ?_⟩, eval.bind (rest.bind (ReadOnly.pure _ _))⟩
    rcases List.mem_cons.mp hp with rfl | mem
    · exact ⟨v, whole, load⟩
    · exact later p mem

end MojoGrimoire.Soundness
