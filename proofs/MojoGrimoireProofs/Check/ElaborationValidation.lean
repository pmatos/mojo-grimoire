import MojoGrimoireProofs.Check.ElaborationTypes
import MojoGrimoireProofs.Check.ElaborationFoldedBodies

/-!
Whole-program acceptance depends only on the verdicts at the bodies selected
by the original program. Instantiation already uses their single lowering.
The two selection equalities connect to the independent proofs for folding
and indexed calls.
-/

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab
namespace MojoGrimoire.Check.ValidationPreservation

def BodyPasses (prog : Program) (strict : Bool) : Prop :=
  ∃ missing, checkTypes prog strict = .ok missing ∧ checkFlow prog strict missing = .ok ()

theorem tiers_iff (p : Program) (b : Thunk Program) (m : Bool) :
  checkTiers p b m = .ok () ↔ BodyPasses p m ∧ checkInstBodies p b.get m = .ok () := by
  cases t : checkTypes p m with
  | error err => simp [checkTiers, BodyPasses, t, Bind.bind, Except.bind]
  | ok missing =>
    cases f : checkFlow p m missing with
    | error err => simp [checkTiers, BodyPasses, t, f, Bind.bind, Except.bind]
    | ok done => simp [checkTiers, BodyPasses, t, f, Bind.bind, Except.bind]

theorem checks_iff (p : Program) (b : Thunk Program) :
   checkWithBodies p b = .ok () ↔ checkTiers p b false = .ok () ∧
     (programFolds p = true → checkFolded p = .ok ()) := by
  cases a : checkTiers p b false <;> cases f : programFolds p <;>
    cases c : checkFolded p <;>
    simp [checkWithBodies, a, f, c, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Under source acceptance the direct recheck only has to establish the
actual type and flow passes, together with the folded body pass when present. -/
theorem recheck_iff (s : SourceProgram)
    (folds : programFolds (elabProgram s.core) = programFolds s.core)
    (accepted : checkProgram s.core = .ok ()) :
  checkElaborated (elaborateSource s) = .ok () ↔
    BodyPasses (elaborateSource s).core false ∧
    (programFolds s.core = true → checkFolded (elaborateSource s).core = .ok ()) := by
  let sourceBodies := Thunk.mk fun _ : Unit => elabProgram s.core
  change checkWithBodies s.core sourceBodies = .ok () at accepted
  obtain ⟨first, _⟩ := (checks_iff _ _).mp accepted
  have inst : checkInstBodies (elaborateSource s).core (elaborateSource s).core false = .ok () := by
    rw [checkInstBodies_elaborateSource]
    exact ((tiers_iff _ _ _).mp first).2
  change checkWithBodies (elabProgram s.core) (Thunk.pure (elabProgram s.core)) = .ok () ↔ _
  rw [checks_iff, folds]
  change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨normal, fold⟩
    exact ⟨((tiers_iff _ _ _).mp normal).1, fold⟩
  · rintro ⟨normal, fold⟩
    exact ⟨(tiers_iff _ _ _).mpr ⟨normal, inst⟩, fold⟩


/-- Carry acceptance into the explicit program from preservation at each
ordinary or fieldwise body. Only modes requested by the source are needed. -/
theorem checkElaborated_of_bodies (s : SourceProgram)
    (folds : programFolds (elabProgram s.core) = programFolds s.core)
    (types : ∀ strict, Bodies s.core strict TypeResults)
    (flow : ∀ strict, Bodies s.core strict FlowResults)
    (folded : programFolds s.core = true → ∀ a b, LoweredBody s.core a b →
      Accepts (checkBody s.core false .type .ends a true) → Accepts (checkBody (elabProgram s.core) false .type .ends b true))
    (accepted : checkProgram s.core = .ok ()) : checkElaborated (elaborateSource s) = .ok () := by
  apply (recheck_iff s folds accepted).mpr
  let sourceBodies := Thunk.mk fun _ : Unit => elabProgram s.core
  change checkWithBodies s.core sourceBodies = .ok () at accepted
  obtain ⟨normal, fold⟩ := (checks_iff _ _).mp accepted
  have transfer (mode : Bool) (ok : checkTiers s.core sourceBodies mode = .ok ()) :
      BodyPasses (elaborateSource s).core mode := by
    obtain ⟨⟨missing, typed, checked⟩, _⟩ := (tiers_iff _ _ _).mp ok
    exact ⟨missing, types_carry s.core mode (types mode) missing typed,
      flow_of_bodies s.core mode missing (flow mode) checked⟩
  exact ⟨transfer false normal, fun enabled => folded_of_bodies _ (folded enabled) (fold enabled)⟩

end MojoGrimoire.Check.ValidationPreservation
