import MojoGrimoireProofs.Soundness.Execution

/-!
What the cells of a store hold in the programs that the check of the ends accepts, and
what a run keeps of a store (`Grown`).
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp

/-- A value that takes no function of the program to copy, move or destroy: a number, a truth value, `None`, or
a list of such values, each of which can be read. -/
def Flat : Value → Prop
  | .int _ | .intLit _ | .bool _ | .none => True
  | .list es _ => es.Counted ∧ ∀ v : { v // v ∈ es.toList }, Flat v.1
  | _ => False
decreasing_by simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem v.2; omega

/-- What a cell holds: such a value, or nothing. -/
def Plain (v : Value) : Prop := v = .uninit ∨ Flat v

/-- Whether the value is a struct. A cell that holds one is lent: no variable of its own is in it. -/
def isStruct : Value → Bool
  | .struct .. => true
  | _ => false

theorem Plain.other {v : Value} (h : Plain v) : isStruct v = false := by
  rcases h with rfl | h
  · rfl
  · cases v <;> first | rfl | (simp [Flat] at h; done)

/-- The cell `l` holds a plain value. -/
def Loose (s : Array Value) (l : Nat) : Prop := ∃ v, s[l]? = some v ∧ isStruct v = false

theorem Loose.lt {s : Array Value} {l : Nat} (h : Loose s l) : l < s.size := by
  obtain ⟨v, h, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

/-- What a later store `s'` keeps of the store `s`: its structs, and that its other cells hold none. -/
def Grown (s s' : Array Value) : Prop := ∀ (l : Nat) (v : Value), s[l]? = some v →
  s'[l]? = some v ∨ isStruct v = false ∧ Loose s' l

theorem Grown.refl {s : Array Value} : Grown s s := fun _ _ h => .inl h

theorem Grown.loose {s s' : Array Value} (g : Grown s s') {l : Nat} (h : Loose s l) : Loose s' l := by
  obtain ⟨v, e, no⟩ := h
  exact (g l v e).elim (fun e => ⟨v, e, no⟩) (·.2)

theorem Grown.trans {s s' s'' : Array Value} (a : Grown s s') (b : Grown s' s'') : Grown s s'' := by
  intro l v e
  rcases a l v e with e | ⟨no, h⟩
  · exact b l v e
  · exact .inr ⟨no, b.loose h⟩

theorem Grown.lent {s s' : Array Value} (g : Grown s s') {l : Nat} {v : Value} (e : s[l]? = some v) (is : isStruct v = true) :
    s'[l]? = some v := (g l v e).resolve_right fun h => by rw [is] at h; cases h.1

theorem Grown.size {s s' : Array Value} (g : Grown s s') : s.size ≤ s'.size := by
  rcases Nat.eq_zero_or_pos s.size with e | e
  · omega
  · have e' : s[s.size - 1]? = some s[s.size - 1] := Array.getElem?_eq_getElem (by omega)
    rcases g _ _ e' with h | ⟨-, h⟩
    · have := (Array.getElem?_eq_some_iff.mp h).1; omega
    · have := h.lt; omega

theorem Grown.push {s : Array Value} {v : Value} : Grown s (s.push v) := fun l w e => .inl (by
  have := (Array.getElem?_eq_some_iff.mp e).1
  rw [Array.getElem?_push, ite_eq_right (by omega), e])

/-- A store in which only cells that held no struct have changed, and hold none. -/
theorem Grown.some {s s' : Array Value} {L : Nat → Prop} (rest : ∀ l, l < s.size → ¬ L l → s'[l]? = s[l]?)
    (now : ∀ l, L l → l < s.size → Loose s l ∧ Loose s' l) : Grown s s' := by
  intro l v e
  have lt := (Array.getElem?_eq_some_iff.mp e).1
  by_cases h : L l
  · obtain ⟨⟨w, e', no⟩, b⟩ := now l h lt
    rw [e] at e'; cases e'
    exact .inr ⟨no, b⟩
  · exact .inl ((rest l lt h).trans e)

end MojoGrimoire.Soundness.Ended
