import MojoGrimoire.Check.ElaborationTypeAlias
import MojoGrimoire.Check.ElaborationTempPrefix
import MojoGrimoire.Check.ElaborationTempEnd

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
declaration back. Declaring, filling and destroying a hidden cell keeps
it.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- The bindings of `vs` that are not hidden cells. -/
def erase (vs : List VarState) : List VarState := vs.filter (fun v => !isTempName v.name)

/-- The explicit state `lowered` agrees with the source state `s` on every
field but the variables. Its variables, with the hidden cells left out,
have the names, declared types and access modes of the source's, position
by position. -/
def Erased (s lowered : State) : Prop :=
  Aligned s.vars (erase lowered.vars) ∧ lowered = {s with vars := lowered.vars}

theorem erase_aligned {a b : List VarState} (h : Aligned a b) : Aligned (erase a) (erase b) := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons u us ih =>
    cases b with
    | nil => cases h
    | cons w ws =>
      simp only [Aligned,List.map_cons,List.cons.injEq] at h
      have name : u.name = w.name := congrArg Prod.fst h.1
      have tail := ih h.2
      by_cases hidden : isTempName u.name = true
      · simp only [erase,List.filter_cons,hidden,← name,Bool.not_true,Bool.false_eq_true,ite_false]
        exact tail
      · simp only [Bool.not_eq_true] at hidden
        simp only [erase,List.filter_cons,hidden,← name,Bool.not_false,ite_true,Aligned,List.map_cons,
          List.cons.injEq]
        exact ⟨h.1,tail⟩

theorem erase_names (vs : List VarState) : ∀ v ∈ erase vs, isTempName v.name = false := by
  intro v mem
  simpa [erase] using (List.mem_filter.mp mem).2

/-- An erased list holds no hidden cell, so neither does a list aligned
with it. -/
theorem aligned_plain {a b : List VarState} (h : Aligned a b) (plain : ∀ v ∈ b, isTempName v.name = false) :
    ∀ v ∈ a, isTempName v.name = false := by
  intro v mem
  have key : bindingKey v ∈ b.map bindingKey := by
    rw [← show a.map bindingKey = b.map bindingKey from h]; exact List.mem_map_of_mem mem
  obtain ⟨w,inB,same⟩ := List.mem_map.mp key
  have name : w.name = v.name := congrArg Prod.fst same
  rw [← name]; exact plain w inB

theorem Erased.plain {s lowered : State} (r : Erased s lowered) : ∀ v ∈ s.vars, isTempName v.name = false :=
  aligned_plain r.1 (erase_names _)

/-- A source name is found in the same binding with or without the hidden
cells. -/
theorem find_erase (x : Name) (plain : isTempName x = false) (vs : List VarState) :
    vs.find? (·.name == x) = (erase vs).find? (·.name == x) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hidden : isTempName v.name = true
    · have other : (v.name == x) = false := by
        simp only [beq_eq_false_iff_ne]
        intro same; rw [same] at hidden; rw [hidden] at plain; cases plain
      simp only [erase,List.filter_cons,hidden,Bool.not_true,Bool.false_eq_true,ite_false,List.find?_cons,
        other] at ih ⊢
      exact ih
    · simp only [Bool.not_eq_true] at hidden
      simp only [erase,List.filter_cons,hidden,Bool.not_false,ite_true,List.find?_cons] at ih ⊢
      split <;> first | rfl | exact ih

/-- The relation survives a step of the source and a step of the explicit
form that each keep the shape of its state. -/
theorem Erased.step {s s' lowered lowered' : State} (r : Erased s lowered) (src : Same s s')
    (low : Same lowered lowered') : Erased s' lowered' := by
  refine ⟨src.1.symm.trans (r.1.trans (erase_aligned low.1)),?_⟩
  have shape := low.2.trans (congrArg (fun st => {st with vars := lowered'.vars}) r.2)
  have source := congrArg (fun st => {st with vars := lowered'.vars}) src.2
  exact shape.trans source.symm

/-- Every visible source binding has its declaration in the explicit
state. -/
theorem Erased.extends {s lowered : State} (r : Erased s lowered) : Extends s lowered := by
  intro x v seen
  have mem : v ∈ s.vars := List.mem_of_find?_eq_some seen
  have name : v.name = x := by simpa using List.find?_some seen
  have plain : isTempName x = false := name ▸ r.plain v mem
  obtain ⟨w,found,ty,access⟩ := r.1.find x v seen
  refine ⟨w,?_,ty,access⟩
  change lowered.vars.find? (·.name == x) = some w
  rw [find_erase x plain]; exact found

/-- A visible binding of a source name in the explicit state has the
declaration of the source's binding. -/
theorem Erased.back {s lowered : State} (r : Erased s lowered) (x : Name) (plain : isTempName x = false)
    (w : VarState) (seen : visible x lowered = some w) :
    ∃ v, visible x s = some v ∧ v.ty = w.ty ∧ v.access = w.access := by
  change lowered.vars.find? (·.name == x) = some w at seen
  rw [find_erase x plain] at seen
  exact r.1.symm.find x w seen

theorem Erased.silent {s lowered : State} (r : Erased s lowered) (quiet : Silent s) : Silent lowered := by
  rw [r.2]; exact quiet

theorem Erased.phase {s lowered : State} (r : Erased s lowered) (phase : s.phase ≠ .inst) :
    lowered.phase ≠ .inst := by
  rw [r.2]; exact phase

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
  · obtain ⟨_,eq⟩ := r
    cases s; cases lowered
    simp only [State.mk.injEq] at eq
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
    rfl

/-- An owned hidden cell of a declarable type may be destroyed. -/
theorem cell_legal (p : Program) (s : State) (x : Name) (v : VarState) (seen : visible x s = some v)
    (owned : v.access = .owned) : Legal p s (.var x) := by
  refine ⟨v,v.ty,seen,?_,rfl,by rw [owned],by rw [owned]; rfl⟩
  rw [placeTy,StateT.run_bind,lookup_visible x s v seen]
  rfl

/-- Replacing the binding found for a name by one with the same name,
declared type and access mode keeps the shape. -/
theorem set_found (s : State) (v w : VarState) (seen : visible v.name s = some v) (name : w.name = v.name)
    (ty : w.ty = v.ty) (access : w.access = v.access) :
    Same s {s with vars := setVar.go w s.vars} := by
  change s.vars.find? (·.name == v.name) = some v at seen
  obtain ⟨_,pre,post,shape,skip⟩ := List.find?_eq_some_iff_append.mp seen
  have skip' : ∀ a ∈ pre, a.name ≠ v.name := by simpa using skip
  refine ⟨?_,rfl⟩
  rw [shape,replace_visible v w name pre post skip']
  simp [Aligned,bindingKey,name,ty,access]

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
