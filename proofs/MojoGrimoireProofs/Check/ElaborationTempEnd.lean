import MojoGrimoireProofs.Check.ElaborationRootCleanup

/-!
Each generated temporary declaration creates a distinct, visible blank
cell. Its value may change any other binding while leaving this cell
vacant. Filling it and ending it with an expression-boundary destruction
then produces the exact vacant, moved state.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab TempPrefixPreservation SlotPreservation ElaborationFrame

theorem issued_distinct {p : Program} {k : Nat} {out : Temps} (h : Allocates p (k,[]) out) : (out.2.map Prod.fst).Nodup := by
  induction h with
  | same => simp
  | @issue n cells before ty _ ih =>
    apply List.nodup_cons.mpr; refine ⟨?_,ih⟩
    intro mem
    obtain ⟨x,hit,eq⟩ := List.mem_map.mp mem
    have bound := before.bounded x hit
    omega

theorem issued_visible {p : Program} (s : State) (start : Nat) (out : Temps) (allocated : Allocates p (start,[]) out)
    (d : Nat × Ty) (issued : d ∈ out.2) : visible (tempName d.1) (newState s out.2) = some (SlotPreservation.vacant (tempName d.1) d.2 []) := by
  obtain ⟨pre,tail,split⟩ := List.append_of_mem issued
  let cell (a : Nat × Ty) := SlotPreservation.vacant (tempName a.1) a.2 []
  have distinct := issued_distinct allocated
  rw [split,List.map_append,List.map_cons,List.nodup_append] at distinct
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp [SlotPreservation.vacant],pre.map cell,tail.map cell ++ s.vars,?_,?_⟩
  · simp [newState,split,cell,List.append_assoc]
  · intro v mem
    obtain ⟨x,prior,rfl⟩ := List.mem_map.mp mem
    simp only [cell,SlotPreservation.vacant,Bool.not_eq_true',beq_eq_false_iff_ne]
    intro same
    exact distinct.2.2 x.1 (List.mem_map.mpr ⟨x,prior,rfl⟩) d.1 List.mem_cons_self (tempName_injective same)


theorem temp_evaluation (prog : Program) (e : Expr) (x : Name) (asRef : Bool) :
    checkExprAs prog asRef (.temp x e) = (do checkTemp x (← checkExprAs prog asRef e)) := by
  by_cases literal : ∃ a, e = .list .int [a]
  · obtain ⟨a,rfl⟩ := literal
    rw [checkExprAs.eq_23]
    rfl
  · rw [checkExprAs]
    · rfl
    · exact fun a h => literal ⟨a,h⟩

/-- The issued cell survives its operand, fills at the issued type, and is
then destroyed by the expression-boundary rule. -/
theorem issued_fill_end (terms : Program) {source : Program} (s mid : State)
    (start : Nat) (out : Temps) (allocated : Allocates source (start,[]) out) (d : Nat × Ty) (issued : d ∈ out.2)
    (e : Expr) (asRef : Bool) (value : (checkExprAs terms asRef e).run (newState s out.2) = .ok (d.2,mid))
    (kept : Keeps (tempName d.1) (checkExprAs terms asRef e)) (phase : mid.phase ≠ .inst) :
    ∃ before after : List VarState,
      mid.vars = before ++ vacant (tempName d.1) d.2 [] :: after ∧
      (checkExprAs terms asRef (.withDrops (.temp (tempName d.1) e) [] [] [.var (tempName d.1)])).run (newState s out.2) =
        .ok (d.2,{mid with vars := before ++ vacant (tempName d.1) d.2 [[]] :: after}) := by
  let x := tempName d.1
  have observed := (kept _ _ _ value).trans (issued_visible s start out allocated d issued)
  obtain ⟨_,before,after,shape,past⟩ := List.find?_eq_some_iff_append.mp observed
  have skip : ∀ a ∈ before, a.name ≠ x := by simpa [x] using past
  have fill := fill_vacant mid x d.2 before after [] (isTempName_tempName d.1) skip
  have same : {mid with vars := before ++ vacant x d.2 [] :: after} = mid := by rw [← shape]
  rw [same] at fill
  have finish := end_cons_owned terms mid before after x d.2 d.2 [[]] [] [] none skip phase
  refine ⟨before,after,shape,?_⟩
  rw [checkExprAs.eq_22]
  · simp only [checkCleanup,Bool.false_and,Bool.false_eq_true,ite_false,checkPreCall,List.isEmpty_nil,ite_true,pure_bind]
    change (do let ty ← checkExprAs terms asRef (.temp x e); endDrops terms [.var x] ty).run (newState s out.2) = _
    rw [temp_evaluation,bind_assoc,StateT.run_bind,value]
    change (do let ty ← checkTemp x d.2; endDrops terms [.var x] ty).run mid = _
    rw [StateT.run_bind,fill]
    exact finish
  · intro _ _ _ wrong; cases wrong
end MojoGrimoire.Check.RootCleanup
