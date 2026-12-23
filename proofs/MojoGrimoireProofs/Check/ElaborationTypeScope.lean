import MojoGrimoireProofs.Check.ElaborationCallChanges

/-!
Declared types and access modes in the visible source scope. Additional hidden cells and different ownership histories preserve the types of successful place projections.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- Original variables retain their declared type and access mode. The new state
can contain extra hidden cells and different initialization histories. -/
def Extends (original lowered : State) : Prop :=
  ∀ x v, visible x original = some v →
    ∃ w, visible x lowered = some w ∧ w.ty = v.ty ∧ w.access = v.access

theorem Extends.refl (s : State) : Extends s s :=
  fun _ v seen => ⟨v,seen,rfl,rfl⟩

theorem Extends.trans {s mid out : State} (h : Extends s mid) (more : Extends mid out) : Extends s out := by
  intro x v seen
  obtain ⟨w,look,ty,access⟩ := h x v seen
  obtain ⟨r,last,t,a⟩ := more x w look
  exact ⟨r,last,t.trans ty,a.trans access⟩

theorem lookup_source (x : Name) (s mid : State) (v : VarState) (got : (lookup x).run s = .ok (v,mid)) :
    visible x s = some v ∧ mid = s := by
  cases h : visible x s with
  | none =>
    change s.vars.find? (·.name == x) = none at h
    simp [lookup,findVar,h] at got; contradiction
  | some w =>
    rw [lookup_visible x s w h] at got
    cases got; exact ⟨rfl,rfl⟩

theorem lift_same {α} (m : Except CheckError α) (s mid out : State) (t : α)
    (ok : (StateT.lift m : CheckM α).run s = .ok (t,mid)) :
    (StateT.lift m : CheckM α).run out = .ok (t,out) := by
  cases m <;> cases ok; rfl

/-- Replacing one visible or shadowed binding with one of the same type and
mode preserves the source scope in both directions. -/
theorem replace_scope (s : State) (before after : List VarState) (v w : VarState)
    (names : w.name = v.name) (types : w.ty = v.ty) (modes : w.access = v.access) :
    Extends {s with vars := before ++ v :: after} {s with vars := before ++ w :: after} := by
  intro x orig present
  unfold visible at present ⊢
  cases earlier : before.find? (·.name == x) with
  | some bound =>
    simp [earlier] at present ⊢
    cases present
    exact ⟨rfl,rfl⟩
  | none =>
    by_cases same : v.name = x
    · simp [earlier,names,same] at present ⊢
      cases present
      exact ⟨types,modes⟩
    · simp [earlier,names,same] at present ⊢
      exact ⟨orig,present,rfl,rfl⟩

def Legal (p : Program) (s : State) (q : Place) : Prop :=
  ∃ v t, visible (splitPlace q).1 s = some v ∧ (placeTy p q).run s = .ok (t,s) ∧
    splitPlace.indexed q = false ∧ (v.access matches .alias ..) = false ∧ v.access.canChange = true

end MojoGrimoire.Check.TypeCleanup
