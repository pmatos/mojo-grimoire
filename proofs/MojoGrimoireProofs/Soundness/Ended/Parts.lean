import MojoGrimoireProofs.Soundness.Ended.Values

/-!
The places that a program of the fragments names: a variable or an element of a
list. An index is checked when the place is located, but the list may be
shorter once the element is read.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S : St} {v w : Value}

theorem Flat.kept (h : Flat v) : Kept v.narrow := ⟨h.narrow, by cases v <;> simp_all [Flat, Value.narrow]⟩

theorem Flat.keptList {es : Storage Value} {c : Nat} (h : Flat (.list es c)) : Kept (.list es c) := ⟨h, rfl⟩

/-- The value at the place `r` is `w`. -/
def Has (S : Array Value) (r : Ref) (w : Value) : Prop := ∃ v, S[r.loc]? = some v ∧ v.get r.path = some w

/-- The place `r` is an element that its list no longer has. -/
def Lacks (S : Array Value) (r : Ref) : Prop :=
  ∃ v j, S[r.loc]? = some v ∧ r.path = [.elem j] ∧ v.get r.path = none

/-- The place `r` is the variable of `b`, or an element of it. -/
def Within (r : Ref) (b : Binding) : Prop := r.loc = b.ref.loc ∧ (r.path = [] ∨ ∃ j, r.path = [.elem j])

theorem Has.whole {S : Array Value} {r : Ref} (path : r.path = []) (cell : S[r.loc]? = some w) : Has S r w :=
  ⟨w, cell, by rw [path]; rfl⟩

theorem Has.unique {S : Array Value} {r : Ref} {w' : Value} (a : Has S r w) (b : Has S r w') : w = w' := by
  obtain ⟨v, c, e⟩ := a
  obtain ⟨v', c', e'⟩ := b
  rw [c] at c'; cases c'
  rw [e] at e'; cases e'; rfl

theorem Has.not {S : Array Value} {r : Ref} (a : Has S r w) (b : Lacks S r) : False := by
  obtain ⟨v, c, e⟩ := a
  obtain ⟨v', j, c', -, e'⟩ := b
  rw [c] at c'; cases c'
  rw [e] at e'; cases e'

theorem Has.cell {S S' : Array Value} {r : Ref} (a : Has S r w) (same : S'[r.loc]? = S[r.loc]?) : Has S' r w := by
  obtain ⟨v, c, e⟩ := a
  exact ⟨v, same.trans c, e⟩

theorem Lacks.cell {S S' : Array Value} {r : Ref} (a : Lacks S r) (same : S'[r.loc]? = S[r.loc]?) : Lacks S' r := by
  obtain ⟨v, j, c, e⟩ := a
  exact ⟨v, j, same.trans c, e⟩

theorem Flat.elem {es : Storage Value} {c j : Nat} (h : Flat (.list es c)) (e : es[j]? = some w) : Flat w := by
  refine (Flat.list.mp h).2 w ?_
  rw [← Storage.getElem?_toList] at e
  exact List.mem_of_getElem? e

theorem Flat.part {j : Nat} (h : Flat v) (e : v.get [.elem j] = some w) : Flat w := by
  cases v with
  | list es c =>
    simp only [Value.get, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at e
    exact h.elem e
  | uninit => simp [Flat] at h
  | _ => simp [Value.get] at e

/-- What a place of a variable that holds `v` is: it has a value with no parts, or lacks one. -/
theorem Within.cases {S : Array Value} {r : Ref} {b : Binding} (is : Within r b) (h : Flat v) (cell : S[b.ref.loc]? = some v) :
    (∃ w, Has S r w ∧ Flat w) ∨ Lacks S r := by
  obtain ⟨loc, path | ⟨j, path⟩⟩ := is
  · exact .inl ⟨v, .whole path (loc ▸ cell), h⟩
  · cases e : v.get [.elem j] with
    | some w => exact .inl ⟨w, ⟨v, loc ▸ cell, path ▸ e⟩, h.part e⟩
    | none => exact .inr ⟨v, j, loc ▸ cell, path, path ▸ e⟩

theorem Has.readWhole {r : Ref} (h : Has S.store r w) (f : w.initialized = true) (el : Bool) : Sure T (readRef r el) S w S := by
  obtain ⟨v, cell, part⟩ := h
  have look : Sure T (inspectRef r) S w S := by
    intro D
    have state : (get : EvalM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
    unfold inspectRef
    rw [runReadBind, state]
    simp only [St.at, cell, part]
    rfl
  unfold readRef
  refine look.bind ?_
  have whole : (readValue w : EvalM Value) = Pure.pure w := by simp [readValue, f]
  rw [whole]
  split <;> split <;> exact .pure

theorem Has.read {r : Ref} (h : Has S.store r w) (f : Flat w) (el : Bool) : Sure T (readRef r el) S w S :=
  h.readWhole f.initialized el

theorem Lacks.read {r : Ref} (h : Lacks S.store r) (el : Bool) (D : Nat) :
    (readRef r el).run (S.at T D) = (.error (.error .indexOutOfBounds), S.at T D) := by
  obtain ⟨v, j, cell, path, part⟩ := h
  have state : (get : EvalM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold readRef inspectRef
  rw [runReadBind, runReadBind, state]
  rw [path] at part
  simp only [St.at, cell, missingPart, path, part, List.any_cons, List.any_nil, Bool.or_false, ite_true]
  rfl

/-- Where an index leads in a variable that holds `v`: the same place in both runs, or the same error. -/
theorem indexed {b : Binding} (path : b.ref.path = []) (h : Kept v) (k : Int) : ∃ res : Except Signal Result,
    (∀ (T : Thunk (List Name)) (S : St) (D : Nat), S.store[b.ref.loc]? = some v →
      (indexedRef (.ref b.ref) k).run (S.at T D) = (res, S.at T D)) ∧ (∀ e, res = .error e → Hard e) ∧
    ∀ a, res = .ok a → ∃ r w, a = .ref r ∧ Within r b ∧ v.get r.path = some w ∧ Flat w := by
  have read (T : Thunk (List Name)) (S : St) (D : Nat) (cell : S.store[b.ref.loc]? = some v) :
      (indexedRef (.ref b.ref) k).run (S.at T D) = ((do
        match v with
        | .list es _ => do pure (.ref { b.ref with path := b.ref.path ++ [.elem (← position es.length k)] })
        | .int _ => do let _ ← position 1 k; pure (.ref b.ref)
        | _ => stuck "index into a value that is not a sequence" : EvalM Result)).run (S.at T D) := by
    unfold indexedRef
    rw [runReadBind]
    simp only [Result.read, Has.read (.whole path cell) h.1 false D]
    obtain ⟨f, n⟩ := h
    cases v <;> first | rfl | (simp [Flat] at f; done) | (simp [Value.narrow] at n; done)
  have bounds (n : Nat) (i : Int) : position n i = (if 0 ≤ i && i < n then Pure.pure i.toNat else fail .indexOutOfBounds) := rfl
  obtain ⟨f, n⟩ := h
  cases v with
  | list es c =>
    simp only [bounds] at read
    by_cases inside : (decide (0 ≤ k) && decide (k < es.length)) = true
    · simp only [inside, ite_true, pure_bind] at read
      refine ⟨_, read, nofun, ?_⟩
      intro a e; cases e
      have lt : k.toNat < es.toList.length := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
        rw [Storage.length_toList]; omega
      have get : es[k.toNat]? = some es.toList[k.toNat] := by
        rw [← Storage.getElem?_toList]; exact List.getElem?_eq_getElem lt
      refine ⟨_, es.toList[k.toNat], rfl, ⟨rfl, .inr ⟨k.toNat, by rw [path]; rfl⟩⟩, ?_, f.elem get⟩
      simp [path, Value.get, get]
    · simp only [inside] at read
      exact ⟨_, read, by intro e h; cases h; trivial, by intro a h; cases h⟩
  | int i =>
    simp only [bounds] at read
    by_cases inside : (decide (0 ≤ k) && decide (k < (1 : Nat))) = true
    · simp only [inside, ite_true, pure_bind] at read
      refine ⟨_, read, nofun, ?_⟩
      intro a e; cases e
      exact ⟨b.ref, .int i, rfl, ⟨rfl, .inl path⟩, by rw [path]; rfl, f⟩
    · simp only [inside] at read
      exact ⟨_, read, by intro e h; cases h; trivial, by intro a h; cases h⟩
  | _ => exact ⟨_, read, by intro e h; cases h; trivial, by intro a h; cases h⟩

end MojoGrimoire.Soundness.Ended
