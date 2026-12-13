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

theorem memberWitness (p : Program) (strict : Bool) (sim : Bodies p strict FlowResults) (i : Nat) (sd : StructDecl)
    (hs : p.structs[i]? = some sd) (m : Member) (w : Name) (k : Phase → Stage → Except CheckError BodyResult)
    (head : memberCheck (elabProgram p) strict (elabStruct p sd) (resolvedInOrder (elabProgram p)) m = some (w,k)) :
  ∃ old, memberCheck p strict sd (resolvedInOrder p) m = some (w,old) ∧ FlowPreserves (old .flow) (k .flow) := by
  have found := member_sim p strict sim i sd hs m
  rw [head] at found
  cases h : memberCheck p strict sd (resolvedInOrder p) m with
  | none => rw [h] at found; cases found
  | some pair =>
    obtain ⟨v,old⟩ := pair
    rw [h] at found
    obtain ⟨rfl,step⟩ := found
    exact ⟨old,rfl,step⟩

theorem declarationWitness (p : Program) (strict : Bool) (sim : Bodies p strict FlowResults) (a : Action)
    (inElab : a ∈ declBodies (elabProgram p) strict .flow) :
  ∃ old, (a.1,old) ∈ declBodies p strict .flow ∧ FlowPreserves old a.2 := by
  simp only [declBodies,declOrder_eq,List.mem_flatMap] at inElab ⊢
  have fs : (elabProgram p).funs = p.funs.map (elabFun p) := rfl
  have ss : (elabProgram p).structs = p.structs.map (elabStruct p) := rfl
  obtain ⟨d,mem,select⟩ := inElab
  cases d with
  | func i =>
    cases h : p.funs[i]? with
    | none => simp [fs,h] at select
    | some fd =>
      simp only [fs,List.getElem?_map,h,Option.map_some,Option.toList_some,List.mem_singleton] at select
      subst a
      refine ⟨_,⟨.func i,mem,?_⟩,sim.funs _ _ h⟩
      simp [h,elabFun]
  | struct i ms =>
    cases h : p.structs[i]? with
    | none => simp [ss,h] at select
    | some sd =>
      simp only [ss,List.getElem?_map,h,Option.map_some,List.mem_filterMap] at select
      obtain ⟨m,hm,act⟩ := select
      cases hd : memberCheck (elabProgram p) strict (elabStruct p sd) (resolvedInOrder (elabProgram p)) m with
      | none => rw [hd] at act; cases act
      | some pair =>
        obtain ⟨w,k⟩ := pair
        rw [hd] at act
        cases act
        obtain ⟨old,found,yes⟩ := memberWitness p strict sim i sd h m w k hd
        refine ⟨old .flow,⟨.struct i ms,mem,?_⟩,yes⟩
        simp only [h,List.mem_filterMap]
        exact ⟨m,hm,by simp [found]⟩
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

def errorsStep : Action → Except Rejection (ForInStep PUnit)
  | (w, check) => do
    if let .error e := check .ends then
      if e matches .partiallyDestroyed _ then
        let _ ← (check .uses).mapError (⟨w, ·⟩)
      throw ⟨w, e⟩
    return .yield .unit

theorem missing_eq (missing : List Rejection) (xs : List Action) :
  (forIn xs PUnit.unit fun a _ => missingStep missing a) = .ok .unit ↔ ∀ a ∈ xs, missing.find? (·.decl == a.1) = none := by
  rw [list_steps]
  · apply forall_congr';intro a; apply forall_congr';intro _; cases a with
    | mk w check => cases h : missing.find? (·.decl == w) <;> simp [missingStep,h] <;> first | rfl | intro e; cases e
  · rintro ⟨w,check⟩ _ b h; cases e : missing.find? (·.decl == w) <;> simp only [missingStep,e] at h <;> cases h; rfl

theorem errorsStep_success (a : Action) (b : ForInStep PUnit) :
    errorsStep a = .ok b ↔ (∃ r, a.2 .ends = .ok r) ∧ b = .yield .unit := by
  obtain ⟨w, check⟩ := a
  cases h : check .ends with
  | ok pair =>
    simp [errorsStep,h,Except.pure,Pure.pure,eq_comm]
  | error err =>
    change errorsStep (w,check) = .ok b ↔ (∃ r, check .ends = .ok r) ∧ _
    have no : ¬∃ r, check .ends = .ok r := by simp [h]
    rw [iff_false_intro no]
    simp only [false_and, iff_false, errorsStep, h]
    split <;> cases hu : check .uses <;> intro eq <;> cases eq

theorem errors_eq (xs : List Action) :
    (forIn xs PUnit.unit fun a _ => errorsStep a) = .ok .unit ↔ ∀ a ∈ xs, ∃ r, a.2 .ends = .ok r := by
  rw [list_steps]
  · simp [errorsStep_success]
  · exact fun a _ b h => ((errorsStep_success a b).mp h).2

theorem seq_success {ε : Type} (a : Except ε PUnit) (b : Except ε Unit) :
   (a >>= fun _ => b) = .ok () ↔ a = .ok .unit ∧ b = .ok () := by cases a <;> simp [Bind.bind, Except.bind]

theorem flow_iff (p : Program) (strict : Bool) (missing : List Rejection) :
    checkFlow p strict missing = .ok () ↔
    (∀ a ∈ declBodies p strict .flow, (missing.find? (·.decl == a.1)) = none) ∧
    (∀ a ∈ declBodies p strict .flow, ∃ r, a.2 .ends = .ok r) ∧ (findFun p "main").isSome = true := by
  let xs := declBodies p strict .flow
  change (do let _ ← forIn xs PUnit.unit fun a _ => missingStep missing a
             let _ ← forIn xs PUnit.unit fun a _ => errorsStep a
             if (findFun p "main").isNone then (.error ⟨"",.noMain⟩) else .ok ()) = .ok () ↔ _
  rw [seq_success, seq_success, missing_eq, errors_eq]
  cases findFun p "main" <;> simp [xs]

/-- The real whole-program flow phase accepts the lowered program whenever
all accepted body checks at its end stage still accept. The source missing-return
list and its encounter order are preserved by the type phase separately. -/
theorem flow_of_bodies (p : Program) (strict : Bool) (missing : List Rejection) (sim : Bodies p strict FlowResults)
    (ok : checkFlow p strict missing = .ok ()) : checkFlow (elabProgram p) strict missing = .ok () := by
  obtain ⟨returns, bodies, main⟩ := (flow_iff _ _ _).mp ok
  apply (flow_iff _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro a h; obtain ⟨old,mem,_⟩ := declarationWitness p strict sim a h; exact returns (a.1,old) mem
  · intro a h; obtain ⟨old,mem,step⟩ := declarationWitness p strict sim a h; exact step (bodies (a.1,old) mem)
  · simpa only [findFun_eq, Option.isSome_map] using main

end MojoGrimoire.Check.ValidationPreservation
