import MojoGrimoireProofs.Soundness.ScalarWriteEffect
import MojoGrimoireProofs.Check.StmtCases

/-! A successful assignment to a scalar local checks its value, records a
whole-place change, and replaces the same binding with a filled one. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarStmtCheck

namespace ScalarAssign

theorem wholeFilter (us : List Path) : us.filter (fun p => !([].isPrefixOf p)) = [] := by
  simp [List.filter_eq_nil_iff]

theorem wholeInit (prog : Program) (us : List Path) (t : Ty) : initPart prog us t [] = [] := by
  unfold initPart
  rw [wholeFilter]
  rfl

theorem wholeHeld (us : List Path) : initialized (uninitialize us []) [] = false := by
  unfold uninitialize
  split
  · rename_i h
    obtain ⟨p, mem, _⟩ := List.any_eq_true.mp h
    have nonempty : us ≠ [] := fun nil => by simp [nil] at mem
    cases us <;> simp_all [initialized]
  · simp [initialized]

/-- An assignment whose target is a variable in scope runs its remaining
steps: a variable passes the declaration target and is no subscript. -/
theorem declarationPrefix {prog : Program} {s s' : Check.State} (x : Name) (e : Expr)
    (body : CheckM Unit)
    (ok : (if declarationTarget prog x then do
      if (← findVar x).isNone then rejectDeclaration prog x e
      body
    else body).run s = .ok ((),s')) : body.run s = .ok ((),s') := by
  split at ok
  · have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
    rw [bindOk _ find] at ok
    split at ok
    · rw [StateT.run_bind] at ok
      cases h : (rejectDeclaration prog x e).run s with
      | error err => rw [h] at ok; contradiction
      | ok r => exact absurd h (rejectDeclaration_fails prog x e s r)
    · exact ok
  · exact ok

theorem partEndReads (prog : Program) (s : Check.State) (v : VarState) :
    CheckReads (checkPartEnd prog v []) s (fun _ => True) := by
  have reject (err : CheckError) : CheckReads (flowThrowAt .ends err) s (fun _ => True) := by
    unfold flowThrowAt flowCheckAt
    apply CheckReads.bind (CheckReads.get s)
    intro state _
    split <;>
      first | exact CheckReads.fail _ | exact CheckReads.pure _ trivial
  have gate (test : Bool) :
      CheckReads (if test then flowThrowAt .ends (CheckError.partiallyDestroyed v.name) else pure ()) s
        (fun _ => True) := by
    cases test <;> first | exact reject _ | exact CheckReads.pure _ trivial
  exact gate _

end ScalarAssign

end MojoGrimoire.Soundness
