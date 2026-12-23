import MojoGrimoireProofs.Check.ElaborationTypeLocs
import MojoGrimoireProofs.Check.ElaborationCallBorrow

/-!
Releases before a call or a method call in the type pass, including the
release of the old target of an assignment through a local reference. The
locations that the callee borrows are read once the releases are done; in a
quiet state such a read only needs the place typed and the origins of a
reference visible, and an in-place release only needs those locations apart
from the target's.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput CallBorrow

/-- A typed place whose reference origins, if any, are visible. -/
def Readable (p : Program) (s : State) (q : Place) : Prop :=
  ∃ v t, visible (splitPlace q).1 s = some v ∧ (placeTy p q).run s = .ok (t,s) ∧
    ∀ os m sub tmp, v.access = .alias os m sub tmp → ∀ o ∈ os, ∃ w, visible (splitPlace o).1 s = some w

/-- What a callee borrows from an argument at entry is readable, and apart
from the locations `R` that an in-place release ended: a place by its
possible locations, a named cell by itself, and any other argument by the
locations it gives (`locsOf`), which are the same in every state of the
same shape (`locsOf_agrees`). -/
def Borrows (p : Program) (s : State) (R : List Place) : Expr → Prop
  | .place q => Readable p s q ∧ ∀ o ∈ resolvePlace s.vars q, ∀ r ∈ R, overlaps o r = false
  | .temp x _ => Readable p s (.var x)
  | e => ∃ ls, (locsOf p e).run s = .ok (ls,s) ∧
      (∀ l ∈ ls, Readable p s l) ∧ ∀ l ∈ ls, ∀ r ∈ R, overlaps l r = false

theorem apart_none (R ls : List Place) (apart : ∀ l ∈ ls, ∀ r ∈ R, overlaps l r = false) :
    ls.find? (fun l => R.any (overlaps l)) = none := by
  apply List.find?_eq_none.mpr
  intro l mem
  simpa [List.any_eq_false] using apart l mem

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f : Except ε β) = f a := rfl

/-- The locations that an in-place release before a call ends: those of the
assignment's target when the schedule releases that target through a local
reference. -/
def Replaced (s : State) (target : Option Place) (pre : List Place) : List Place :=
  match target with
  | some t => if pre.contains t && (visible (splitPlace t).1 s).any (·.access matches .alias ..)
    then resolvePlace s.vars t else []
  | none => []

theorem replaced_same {s out : State} (frame : Same s out) (target : Option Place) (pre : List Place) :
    Replaced out target pre = Replaced s target pre := by
  cases target with
  | none => rfl
  | some t =>
    have kinds : (visible (splitPlace t).1 out).any (·.access matches .alias ..) =
        (visible (splitPlace t).1 s).any (·.access matches .alias ..) := by
      cases h : visible (splitPlace t).1 s with
      | none =>
        cases g : visible (splitPlace t).1 out with
        | none => rfl
        | some w =>
          obtain ⟨u,found,_,_⟩ := frame.bwd _ w g
          rw [h] at found; cases found
      | some v =>
        obtain ⟨w,look,_,access⟩ := frame.fwd _ v h
        rw [look]; simp only [Option.any_some, access]
    simp only [Replaced,kinds,resolve_same frame]

/-- The pre-call step after the releases: the in-place locations are found
and every borrowed location is read. -/
theorem pre_borrows (s : State) (target : Option Place) (pre : List Place) (aimed : ∀ t, target = some t → ∃ v, visible (splitPlace t).1 s = some v)
    (finish : List Place → CheckM Unit)
    (reads : (finish (Replaced s target pre)).run s = .ok ((),s)) :
    (do
      let mut replaced := []
      if let some q := target then
        if pre.contains q && (← lookup (splitPlace q).1).access matches .alias .. then
          replaced := resolvePlace (← get).vars q
      finish replaced : CheckM Unit).run s = .ok ((),s) := by
  cases target with
  | none => exact reads
  | some t =>
    obtain ⟨v,seen⟩ := aimed t rfl
    have getS : (get : CheckM State).run s = .ok (s,s) := rfl
    rw [bind_value (lookup_visible _ s v seen)]
    have kind : (visible (splitPlace t).1 s).any (·.access matches .alias ..) = (v.access matches .alias ..) := by
      rw [seen]; rfl
    by_cases hit : (pre.contains t && (v.access matches .alias ..)) = true
    · have r : Replaced s (some t) pre = resolvePlace s.vars t := by simp only [Replaced,kind,hit,ite_true]
      rw [r] at reads
      simp only [hit,ite_true]
      rw [bind_value getS]
      exact reads
    · have r : Replaced s (some t) pre = [] := by simp only [Replaced,kind,hit,Bool.false_eq_true,ite_false]
      rw [r] at reads
      simp only [hit,Bool.false_eq_true,ite_false]
      exact reads

theorem Same.aimed {s out : State} (frame : Same s out) {target : Option Place}
    (aimed : ∀ t, target = some t → ∃ v, visible (splitPlace t).1 s = some v) :
    ∀ t, target = some t → ∃ v, visible (splitPlace t).1 out = some v := by
  intro t h
  obtain ⟨v,seen⟩ := aimed t h
  obtain ⟨w,look,_,_⟩ := frame.fwd _ v seen
  exact ⟨w,look⟩

end MojoGrimoire.Check.TypeCleanup
