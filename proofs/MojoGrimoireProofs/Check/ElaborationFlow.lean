import MojoGrimoireProofs.Check.ElaborationBodies

/-!
A successful ownership-flow pass has an entry point, no missing return at
any scheduled declaration, and successful end-stage validation at every
body. These conditions suffice even when an end error would have triggered
a second visit to report an earlier use error. They transfer through the
original and elaborated declaration orders when individual bodies preserve
successful flow validation.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

abbrev Action := Name × (Stage → Except CheckError BodyResult)
abbrev Accepts {ε α : Type} (x : Except ε α) := ∃ a, x = .ok a

def FlowPreserves (a b : Stage → Except CheckError BodyResult) := Accepts (a .ends) → Accepts (b .ends)

abbrev FlowResults (old new : BodyCheck) := FlowPreserves (old .flow) (new .flow)
theorem list_steps {ε α : Type} (xs : List α) (step : α → Except ε (ForInStep PUnit))
  (cont : ∀ a ∈ xs, ∀ b, step a = .ok b → b = .yield .unit) :
  (forIn xs PUnit.unit fun a _ => step a) = .ok .unit ↔ ∀ a ∈ xs, step a = .ok (.yield .unit) := by
  induction xs with
  | nil => simp; rfl
  | cons a rest ih =>
    rw [List.forIn_cons]
    have tail := ih (fun x mem => cont x (List.mem_cons_of_mem _ mem))
    cases h : step a with
    | error err => simp [h,Bind.bind,Except.bind]
    | ok b => obtain rfl := cont a List.mem_cons_self b h; simp [h,Bind.bind,Except.bind,tail]

def missingStep (missing : List Rejection) : Action → Except Rejection (ForInStep PUnit)
  | (w,_) => do
    if let some r := missing.find? (·.decl == w) then throw r
    return .yield .unit

def errorsStep (abandoned : Name → Option Name) : Action → Except Rejection (ForInStep PUnit)
  | (w, check) => do
    let checked := check .ends
    if let .error e := checked then
      if e matches .partiallyDestroyed _ then
        let _ ← (check .uses).mapError (⟨w, ·⟩)
      else throw ⟨w, e⟩
    if let some x := abandoned w then throw ⟨w, .missingExplicitDestruction x⟩
    let _ ← checked.mapError (⟨w, ·⟩)
    return .yield .unit

theorem missing_eq (missing : List Rejection) (xs : List Action) :
  (forIn xs PUnit.unit fun a _ => missingStep missing a) = .ok .unit ↔ ∀ a ∈ xs, missing.find? (·.decl == a.1) = none := by
  rw [list_steps]
  · apply forall_congr';intro a; apply forall_congr';intro _; cases a with
    | mk w check => cases h : missing.find? (·.decl == w) <;> simp [missingStep,h] <;> first | rfl | intro e; cases e
  · rintro ⟨w,check⟩ _ b h; cases e : missing.find? (·.decl == w) <;> simp only [missingStep,e] at h <;> cases h; rfl

theorem errorsStep_success (abandoned : Name → Option Name) (a : Action) (b : ForInStep PUnit) :
    errorsStep abandoned a = .ok b ↔ ((∃ r, a.2 .ends = .ok r) ∧ abandoned a.1 = none) ∧ b = .yield .unit := by
  obtain ⟨w, check⟩ := a
  cases h : check .ends with
  | ok pair =>
    cases left : abandoned w <;>
      simp [errorsStep, h, left, Except.pure, Pure.pure, Bind.bind, Except.bind, Except.mapError, eq_comm] <;> nofun
  | error err =>
    have no : ¬∃ r, check .ends = .ok r := by simp [h]
    refine iff_of_false (fun eq => ?_) fun ok => no ok.1.1
    simp only [errorsStep, h] at eq
    split at eq
    · cases h : check .uses <;> cases left : abandoned w <;> rw [h, left] at eq <;> cases eq
    · cases eq

theorem errors_eq (abandoned : Name → Option Name) (xs : List Action) :
    (forIn xs PUnit.unit fun a _ => errorsStep abandoned a) = .ok .unit ↔
      ∀ a ∈ xs, (∃ r, a.2 .ends = .ok r) ∧ abandoned a.1 = none := by
  rw [list_steps]
  · simp [errorsStep_success]
  · exact fun a _ b h => ((errorsStep_success abandoned a b).mp h).2

theorem seq_success {ε : Type} (a : Except ε PUnit) (b : Except ε Unit) :
   (a >>= fun _ => b) = .ok () ↔ a = .ok .unit ∧ b = .ok () := by cases a <;> simp [Bind.bind, Except.bind]

theorem flow_iff (p : Program) (strict : Bool) (missing : List Rejection) (abandoned : Name → Option Name) :
    checkFlow p strict missing abandoned = .ok () ↔
    (∀ a ∈ declBodies p strict .flow, (missing.find? (·.decl == a.1)) = none) ∧
    (∀ a ∈ declBodies p strict .flow, (∃ r, a.2 .ends = .ok r) ∧ abandoned a.1 = none) ∧
    (findFun p "main").isSome = true := by
  let xs := declBodies p strict .flow
  change (do let _ ← forIn xs PUnit.unit fun a _ => missingStep missing a
             let _ ← forIn xs PUnit.unit fun a _ => errorsStep abandoned a
             if (findFun p "main").isNone then (.error ⟨"",.noMain⟩) else .ok ()) = .ok () ↔ _
  rw [seq_success, seq_success, missing_eq, errors_eq]
  cases findFun p "main" <;> simp [xs]

end MojoGrimoire.Check.ValidationPreservation
