import MojoGrimoireProofs.Check.ElaborationTypeAlias
import MojoGrimoireProofs.Check.ElaborationTempPrefix
import MojoGrimoireProofs.Check.ElaborationTempEnd

/-!
The hidden cells of the explicit form in the type pass. Elaboration
declares a hidden variable (`isTempName`) for each temporary origin before
its statement, fills it where the temporary is made and destroys it once
its last reference is used. A source state and an explicit state are
related (`Erased`) when they agree on every field but the variables, and
the variables agree on their names, declared types and access modes,
position by position, once the hidden cells are left out. Records of
initialization may differ. The relation gives every source binding its
declaration in the explicit state, and every visible source name the same
declaration back. Declaring and filling a hidden cell keeps it, and a
cell may be destroyed.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- A place that may be destroyed in the source state may be destroyed in
the explicit one. -/
theorem Erased.legal {p : Program} {s lowered : State} {q : Place} (r : Erased s lowered) (legal : Legal p s q) :
    Legal p lowered q :=
  legal.extends r.extends

/-- Declaring the hidden cells of a statement before it keeps the relation
with the source state at the statement, whose record of changes starts
empty. -/
theorem Erased.declare {s lowered : State} (r : Erased s lowered) (cells : List (Nat × Ty)) :
    Erased {s with changes := []} {TempPrefixPreservation.newState lowered cells with changes := []} := by
  have cellsErase : erase (cells.map (fun (d : Nat × Ty) => vacant (tempName d.1) d.2 [])) = [] := by
    unfold erase
    rw [List.filter_eq_nil_iff]
    intro v mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    simp [vacant,isTempName_tempName]
  refine ⟨?_,?_⟩
  · simp only [TempPrefixPreservation.newState]
    rw [show erase (cells.map (fun (d : Nat × Ty) => vacant (tempName d.1) d.2 []) ++ lowered.vars) =
      erase lowered.vars by simp only [erase,List.filter_append] at cellsErase ⊢; rw [cellsErase]; rfl]
    exact r.1
  · exact congrArg (fun st : State =>
      {st with vars := cells.map (fun (d : Nat × Ty) => vacant (tempName d.1) d.2 []) ++ st.vars, changes := []}) r.2

/-- Filling a visible owned hidden cell with a value of its declared type
succeeds in a quiet state and keeps the shape. -/
theorem fill_cell (s : State) (x : Name) (v : VarState) (t : Ty) (seen : visible x s = some v)
    (hidden : isTempName x = true) (owned : v.access = .owned) (ty : v.ty = t) (quiet : Silent s) :
    ∃ out, Same s out ∧ (checkTemp x t).run s = .ok (t,out) := by
  have name : v.name = x := by
    change s.vars.find? (·.name == x) = some v at seen
    simpa using List.find?_some seen
  let w : VarState := { v with uninit := [], moved := [], held := [[]], touched := [], pieces := [] }
  refine ⟨{s with vars := setVar.go w s.vars},set_found s v w (name ▸ seen) rfl rfl rfl,?_⟩
  have look := lookup_visible x s v seen
  have flagged : (isTempName x && v.access == .owned) = true := by rw [hidden,owned]; rfl
  have typed : (expect v.ty t).run s = .ok ((),s) := by
    rw [ty]; simp [expect]; rfl
  have skipped : (flowThrow (CheckError.duplicate x)).run s = .ok ((),s) := skip_flow s quiet .uses _
  rw [checkTemp,bind_value look]
  simp only [flagged,ite_true]
  rw [bind_value typed]
  cases h : v.held.isEmpty
  · simp only [Bool.false_eq_true,ite_false]
    rw [bind_value skipped]; rfl
  · simp only [ite_true]
    rfl

/-- Any other hidden cell is filled once its value is checked. -/
theorem temp_fill (prog : Program) (asRef late scalarArg : Bool) (target : Option Place) (x : Name) (e : Expr)
    (plain : scalarArg = false ∨ ∀ a, e ≠ .list .int [a]) :
    checkExprAs prog asRef (.temp x e) late target scalarArg = (do checkTemp x (← checkExprAs prog asRef e)) := by
  by_cases literal : ∃ a, e = .list .int [a]
  · obtain ⟨a,rfl⟩ := literal
    rcases plain with off | other
    · subst off; rw [checkExprAs.eq_23]; rfl
    · exact absurd rfl (other a)
  · rw [checkExprAs.eq_24 _ _ _ _ _ _ _ (fun a h => literal ⟨a,h⟩)]
    simp

/-- The hidden-cell arm of the explicit form: when the value it holds is
accepted with a type that the cell declares, in a state that keeps the
shape of the starting one, the whole is accepted with that type, and the
filled cell keeps the shape. -/
theorem temp_step (prog : Program) (asRef late scalarArg : Bool) (target : Option Place) (x : Name) (e : Expr)
    (lowered mid : State) (t : Ty) (v : VarState) (plain : scalarArg = false ∨ ∀ a, e ≠ .list .int [a])
    (value : (checkExprAs prog asRef e).run lowered = .ok (t,mid)) (seen : visible x mid = some v)
    (hidden : isTempName x = true) (owned : v.access = .owned) (ty : v.ty = t) (quiet : Silent mid) :
    ∃ out, Same mid out ∧ (checkExprAs prog asRef (.temp x e) late target scalarArg).run lowered = .ok (t,out) := by
  obtain ⟨out,same,filled⟩ := fill_cell mid x v t seen hidden owned ty quiet
  refine ⟨out,same,?_⟩
  rw [temp_fill prog asRef late scalarArg target x e plain,bind_value value]
  exact filled

end MojoGrimoire.Check.TypeCleanup
