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
