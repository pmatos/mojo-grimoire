import MojoGrimoire.Soundness.ScalarCall
import MojoGrimoire.Soundness.ScalarElab
import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarCallOperand

/-!
Validating a statement that calls a function with no arguments, in a
program of scalar functions. The statement checks the call as an
expression, then finds that it points into no temporary. Every step reads
the state and changes nothing, and success finds the function that the
call runs.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A call to a function of a program of scalar functions points into no temporary. -/
theorem tempOrigin_call {prog : Program} {s : Check.State} {f : Name} (fragment : ScalarFunctions prog) :
    CheckReads (tempOrigin prog false (.call f [])) s (· = false) := by
  rw [tempOrigin]
  simp only [findVar, bind_assoc]
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  rw [same]
  split
  · rename_i hsig
    obtain ⟨fd, found, eq⟩ := callSig_ok fragment.1 hsig
    simp [funSig, (fragment.callees fd found).2] at eq
  · simp only [pure_bind]
    split <;> exact CheckReads.pure s rfl

/-- Checking a call statement reads the state, and finds the function that
the call runs. -/
theorem checkedScalarCall {prog : Program} {sig : FunDecl} {s : Check.State} {f : Name}
    (mode : ScalarMode s) (fragment : ScalarFunctions prog)
    (locals : ∀ v ∈ s.vars, v.ty = .int ∨ v.ty = .bool) :
    CheckReads (checkSimple prog sig (.expr (.call f []))) s
      (fun _ => ∃ fd, ScalarCallee prog f fd) := by
  unfold checkSimple
  have setter : checkSetter prog (.call f []) = pure () := rfl
  simp only [setter, pure_bind, checkExpr]
  apply CheckReads.bind (checkedCallOperand mode fragment locals false false none false)
  intro _ typed
  apply CheckReads.bind (tempOrigin_call (s := s) fragment)
  rintro _ rfl
  cases typed with
  | call callee _ _ => exact CheckReads.pure s ⟨_, callee⟩

/-- A checked call statement keeps the frame and every variable's state. -/
theorem checkedCallStmt {prog sig res s s' f} (mode : ScalarMode s) (locals : ScalarVars s.vars)
    (fragment : ScalarFunctions prog)
    (check : (checkSimple prog sig (.expr (.call f []))).run s = .ok ((),s')) :
    CheckedScalarStmt prog res (.expr (.call f [])) s s' := by
  obtain ⟨same, fd, callee⟩ :=
    checkedScalarCall mode fragment (fun v mem => (locals.owned v mem).2) () s' check
  subst s'
  exact .ofScope locals rfl (fun _ => RunsStmt.call callee)
    (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
