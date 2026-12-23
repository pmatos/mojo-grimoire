import MojoGrimoireProofs.Check.ElaborationSignatureValidity
import MojoGrimoireProofs.Check.ElaborationEntry
import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Elab.Elaborate

/-!
An accepted program has structs of distinct names, so a struct's name finds
that struct, and the type phase resolves every struct, so each has fields
of distinct names. A destructor's elaboration drops its fields by name, so
it relies on both.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab ValidationPreservation TempPrefixPreservation

/-- Every struct named in `started` is found and its fields pass their checks. -/
def Resolved (p : Program) (started : List Name) : Prop :=
  ∀ s ∈ started, ∃ sd, findStruct p s = some sd ∧ (checkFieldDecls p sd).result = .ok ()

theorem forIn_inv {α σ ε : Type} (xs : List α) (f : α → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (step : ∀ x ∈ xs, ∀ b r, P b → f x b = .ok r → P r.value) :
    ∀ init out, P init → forIn xs init f = .ok out → P out := by
  induction xs with
  | nil => intro init out h run; cases run; exact h
  | cons x rest ih =>
    intro init out h run
    rw [List.forIn_cons] at run
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at run
    | ok r =>
      have pr := step x List.mem_cons_self init r h hf
      simp only [hf, bind, Except.bind] at run
      cases r with
      | done c => cases run; exact pr
      | yield c => exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) c out pr run

theorem bind_ok {ε α β : Type} (a : Except ε α) (f : α → Except ε β) {v : β} (h : (a >>= f) = .ok v) :
    ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem forIn_marks {α σ ε : Type} (xs : List α) (f : α → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (R : σ → σ → Prop) (D : α → σ → Prop) (refl : ∀ b, R b b) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (mono : ∀ {x b c}, D x b → R b c → D x c)
    (step : ∀ x ∈ xs, ∀ b r, P b → f x b = .ok r → ∃ c, r = .yield c ∧ P c ∧ R b c ∧ D x c) :
    ∀ init out, P init → forIn xs init f = .ok out → P out ∧ R init out ∧ ∀ x ∈ xs, D x out := by
  induction xs with
  | nil => intro init out h run; cases run; exact ⟨h, refl _, fun _ m => nomatch m⟩
  | cons x rest ih =>
    intro init out h run
    rw [List.forIn_cons] at run
    obtain ⟨r, hf, run⟩ := bind_ok _ _ run
    obtain ⟨c, rfl, pc, rc, dc⟩ := step x List.mem_cons_self init r h hf
    obtain ⟨po, ro, dsx⟩ := ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) c out pc run
    refine ⟨po, trans rc ro, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact mono dc ro
    · exact dsx y hy

abbrev TypesAcc := List Rejection × List Name × List (StructDecl × List Member) × List Name

theorem schedule_struct (p : Program) (i : Nat) (sd : StructDecl) (hs : p.structs[i]? = some sd) :
    ∃ ms, Decl.struct i ms ∈ p.declOrder := by
  have idx := range_of_get hs
  unfold Program.declOrder
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have ok := h.2
    simp only [Program.completeOrder, Bool.and_eq_true, List.size_toArray] at ok
    have mem := (completeIndices_perm ok.1.2).mem_iff.mpr idx
    obtain ⟨d, hd, shape⟩ := List.mem_filterMap.mp mem
    cases d with
    | func k => cases shape
    | struct k ms => cases shape; exact ⟨ms, hd⟩
  · refine ⟨sd.defaultMembers, ?_⟩
    apply List.mem_append_left; apply List.mem_map.mpr; refine ⟨(i, sd), ?_, rfl⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨i, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_range (List.mem_range.mp idx), hs⟩⟩

theorem find_unique (structs : List StructDecl) (distinct : (structs.map (·.name)).Nodup) (sd : StructDecl)
    (mem : sd ∈ structs) : structs.find? (·.name == sd.name) = some sd := by
  induction structs with
  | nil => cases mem
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have ne : a.name ≠ sd.name := fun eq => fresh (List.mem_map.mpr ⟨sd, later, eq.symm⟩)
      simp [ne, ih tail later]

end MojoGrimoire.Check.ReceiverPreservation
