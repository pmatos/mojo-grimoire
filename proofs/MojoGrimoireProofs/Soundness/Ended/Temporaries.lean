import MojoGrimoireProofs.Soundness.Ended.OperandStep

/-!
A cell that both runs make for a value of their own, and empty again.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]

/-- The types that the interpreter keeps of locations are nothing that two runs compare. -/
theorem Good.noted (g : Good s S) {l l' : Nat} {u u' : Ty} {no : NoArray u} {no' : NoArray u'} : Good (s.noted l u no) (S.noted l' u' no') :=
  ⟨g.output, g.system, g.size, g.left, g.right⟩

theorem Good.push (g : Good s S) {v V : Value} (p : isStruct v = false → Plain v) (P : isStruct V = false → Plain V) :
    Good { s with store := s.store.push v } { S with store := S.store.push V } where
  output := g.output
  system := g.system
  size := by simp [g.size]
  left l w hw := by
    rw [Array.getElem?_push] at hw
    split at hw
    · cases hw; exact p
    · exact g.left l w hw
  right l w hw := by
    rw [Array.getElem?_push] at hw
    split at hw
    · cases hw; exact P
    · exact g.right l w hw

theorem detTake {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (f : Flat v) :
    Sure T (take r) S v { S with store := S.store.set! r.loc .uninit } := by
  unfold take
  simp only [lift_bind, lift_pure]
  refine (detRead path cell f true).bind ((detWrite path cell _).bind ?_)
  rw [f.blank]
  exact .pure

/-- The store with one more cell, which holds nothing. -/
def St.spare (s : St) : St := { s with store := s.store.push .uninit }

theorem spare_take (s : St) (v : Value) :
    ({ s with store := (s.store.push v).set! s.store.size .uninit } : St) = s.spare := by
  have : (s.store.push v).set! s.store.size .uninit = s.store.push .uninit := by
    apply Array.ext'
    simp
  rw [this]; rfl

theorem Good.spare (g : Good s S) : Good s.spare S.spare := g.push (fun _ => .inl rfl) fun _ => .inl rfl

/-- A new cell in both runs changes no variable. -/
theorem push_moves (g : Good s S) (sc : Scope s.store S.store h env) (v V : Value) :
    Moves h h env s.store S.store (s.store.push v) (S.store.push V) := by
  have old {a : Array Value} {v : Value} : ∀ l, l < a.size → (a.push v)[l]? = a[l]? := fun l lt => by
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  refine ⟨sc.keep .push .push fun l hl => ?_, fun _ h => h, .push, .push, fun l lt _ => old l lt, fun l lt _ => old l lt⟩
  obtain ⟨w, fl, a, a'⟩ := sc.same l hl
  have lt := sc.lt l (held_sub sc l hl)
  exact ⟨w, fl, (old l lt).trans a, (old l (g.size ▸ lt)).trans a'⟩

theorem spare_moves (g : Good s S) (sc : Scope s.store S.store h env) :
    Moves h h env s.store S.store s.spare.store S.spare.store := push_moves g sc _ _

/-- Taking the value out of the cell made for it. -/
theorem detTakeSpare (f : Flat v) : Sure T (take ⟨s.store.size, []⟩) { s with store := s.store.push v } v s.spare := by
  have := detTake (T := T) (S := { s with store := s.store.push v }) (r := ⟨s.store.size, []⟩) rfl (by simp) f
  simp only [] at this
  rwa [spare_take] at this

end MojoGrimoire.Soundness.Ended
