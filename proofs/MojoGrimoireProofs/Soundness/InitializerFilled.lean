import MojoGrimoireProofs.Soundness.InitializerSource

/-!
An initializer that assigns a field of the receiver from a field of the
receiver reads one that is initialized. It matters for `self.x = self.x`,
which takes the value out of the field and puts it back.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool} {e : Expr}
  {t : Ty} {s : Check.State} {receiver : VarState}

/-- A source that reads a field of the receiver reads one that is
initialized. -/
theorem InitializerSource.checkedFilled (source : InitializerSource prog name ps fresh e t)
    (ok : checkProgram prog = .ok ()) (fragment : OpFunctions prog) (structs : PlainStructs prog)
    (params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (frame : ReceiverFrame name ps s receiver) {q : Place} (path : ReceiverField prog name q t) :
    CheckReads (checkExpr prog e) s (fun actual => ScalarCheck.fixedTy actual = true ∧
      (Strict s → actual = t → InitializerValueRuns prog name ps fresh receiver.uninit e t ∧
        (e = .place q → initialized receiver.uninit (splitPlace q).2 = true))) := by
  refine (source.typed fragment params frame).weaken fun _ typed => ⟨ScalarCheck.typed_fixed typed, fun strict eq => ?_⟩
  subst eq
  refine ⟨frame.runs ok fragment structs params (typed.strict strict) source.kind, ?_⟩
  rintro rfl
  cases typed with
  | var => exact (path.field _ rfl).elim
  | refVar => exact (path.field _ rfl).elim
  | elem => exact absurd path.steps (by simp [fieldSteps])
  | field found root param =>
    cases Option.some.inj (root.symm.trans (placeRoot_of_fieldSteps path.steps))
    cases Option.some.inj (frame.found.symm.trans found)
    rcases param.1 with (h | h) | h
    · rw [frame.out] at h; cases h
    · rw [frame.out] at h; cases h
    · exact h.2 strict

end MojoGrimoire.Soundness
