import MojoGrimoireProofs.Check.ElaborationValidation

/-!
Every free function and method of an accepted program has a successfully checked signature. The recorded order or its complete fallback visits each such declaration, including unused declarations.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open ValidationPreservation

theorem range_of_get {α : Type} {xs : List α} {i : Nat} {v : α} (atIndex : xs[i]? = some v) : i ∈ List.range xs.length := by
  have := List.getElem?_eq_some_iff.mp atIndex
  simpa using this.choose

theorem schedule_fun (p : Program) (i : Nat) (fd : FunDecl) (found : p.funs[i]? = some fd) : Decl.func i ∈ p.declOrder := by
  have index := range_of_get found
  unfold Program.declOrder
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have ok := h.2
    simp only [Program.completeOrder,Bool.and_eq_true] at ok
    have mem := (completeIndices_perm ok.1.1).mem_iff.mpr index
    obtain ⟨d,hd,shape⟩ := List.mem_filterMap.mp mem
    cases d with
    | func k => cases shape; exact hd
    | struct k ms => cases shape
  · simp [List.mem_range.mp index]

theorem default_method (sd : StructDecl) (j : Nat) (fd : FunDecl) (found : sd.methods[j]? = some fd) : Member.method j ∈ sd.defaultMembers := by
  have index := range_of_get found
  simp [StructDecl.defaultMembers,List.mem_range.mp index]

theorem schedule_method (p : Program) (i j : Nat) (sd : StructDecl) (fd : FunDecl)
    (hs : p.structs[i]? = some sd) (hm : sd.methods[j]? = some fd) : ∃ ms, Decl.struct i ms ∈ p.declOrder ∧ Member.method j ∈ ms := by
  have idx := range_of_get hs
  have midx := range_of_get hm
  unfold Program.declOrder
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have ok := h.2
    simp only [Program.completeOrder,Bool.and_eq_true,List.size_toArray] at ok
    have mem := (completeIndices_perm ok.1.2).mem_iff.mpr idx
    obtain ⟨d,hd,shape⟩ := List.mem_filterMap.mp mem
    cases d with
    | func k => cases shape
    | struct k ms =>
      cases shape
      refine ⟨ms,hd,?_⟩
      have check := List.all_eq_true.mp ok.2 _ hd
      simp only [List.getElem?_toArray,hs,Option.any_some] at check
      simp only [StructDecl.completeMembers,Bool.and_eq_true] at check
      have mm := (completeIndices_perm check.1.1.2).mem_iff.mpr midx
      obtain ⟨m,hit,shape⟩ := List.mem_filterMap.mp mm
      cases m <;> cases shape
      exact hit
  · refine ⟨sd.defaultMembers,?_,default_method _ _ _ hm⟩
    apply List.mem_append_left; apply List.mem_map.mpr; refine ⟨(i,sd),?_,rfl⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨i, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_range (List.mem_range.mp idx),hs⟩⟩

theorem accepts_bind {α β ε} (a : Except ε α) (f : α → Except ε β) (ok : ∃ b, (a >>= f) = .ok b) : ∃ x, a = .ok x := by
  cases a with
  | ok x => exact ⟨x,rfl⟩
  | error err => obtain ⟨v,h⟩ := ok; cases h

/-- Both parts of checks in turn that succeed do. -/
theorem except_parts {α β ε} {a : Except ε α} {f : α → Except ε β} {v : β} (h : (a >>= f) = .ok v) :
    ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem body_signature (p : Program) (fd : FunDecl) (ph : Phase) (stage : Stage) (strict : Bool) (owner : Option (Option Name))
    (ok : ∃ r, checkBody p strict ph stage fd owner = .ok r) : checkSignature p fd = .ok () := by
  obtain ⟨_,h⟩ := accepts_bind (checkSignature p fd) _ ok
  exact h

theorem free_action (p : Program) (i : Nat) (fd : FunDecl) (found : p.funs[i]? = some fd) :
  (fd.name, fun st => checkFun p false .flow st fd) ∈ declBodies p false .flow := by
  apply List.mem_flatMap.mpr
  refine ⟨.func i, schedule_fun p i fd found,?_⟩
  simp [found]

def paramStep (p : Program) (a : Param) : Except CheckError (ForInStep PUnit) := do
  unless validParam p a || onlyUnproven p a.ty do throw (typeError p a.ty)
  return .yield .unit

/-- What an accepted signature names has all that the types of the library ask of their arguments. -/
theorem signature_proven (p : Program) (fd : FunDecl) (ok : checkSignature p fd = .ok ()) :
    provenTypes p (fd.params.map (·.ty) ++ [fd.result]) = .ok () := by
  unfold checkSignature at ok
  obtain ⟨_, -, ok⟩ := except_parts ok
  obtain ⟨_, -, ok⟩ := except_parts ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  rotate_left
  · cases ok
  split at ok
  · cases ok
  exact ok

/-- A type that is no valid one only for want of a proof is in no accepted signature. -/
theorem proven_not_only {p : Program} {ts : List Ty} (ok : provenTypes p ts = .ok ()) {t : Ty} (mem : t ∈ ts) :
    onlyUnproven p t = false := by
  unfold provenTypes at ok
  split at ok
  · cases ok
  · next none =>
    simp only [onlyUnproven, List.findSome?_eq_none_iff.mp none t mem, Option.isSome_none, Bool.and_false]

theorem signature_types (p : Program) (fd : FunDecl) (ok : checkSignature p fd = .ok ()) (a : Param) (mem : a ∈ fd.params) : validParam p a = true := by
  have proven := proven_not_only (signature_proven p fd ok) (List.mem_append_left _ (List.mem_map.mpr ⟨a, mem, rfl⟩))
  cases d : checkDistinct (fd.params.map Param.name) with
  | error err => simp only [checkSignature,d] at ok; cases ok
  | ok uv =>
    let loop := forIn fd.params PUnit.unit fun a _ => paramStep p a
    have okLoop : loop = .ok .unit := by
      change (do let _ ← checkDistinct (fd.params.map Param.name); let _ ← loop; _) = .ok () at ok
      rw [d] at ok
      obtain ⟨_,h⟩ := accepts_bind loop _ ⟨(),ok⟩
      exact h
    have only (x : Param) (_ : x ∈ fd.params) (out : ForInStep PUnit) (yes : paramStep p x = .ok out) : out = .yield .unit := by
      cases h : validParam p x || onlyUnproven p x.ty <;> simp only [paramStep,h] at yes <;> cases yes
      rfl
    have step := ((list_steps fd.params (paramStep p) only).mp okLoop) a mem
    cases h : validParam p a with
    | false => simp only [paramStep, h, proven, Bool.or_self] at step; cases step
    | true => rfl

end MojoGrimoire.Check.TempPrefixPreservation
