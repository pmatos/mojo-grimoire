import MojoGrimoireProofs.Soundness.Ended.ListLiterals
import MojoGrimoireProofs.Soundness.Ended.CallEnd

/-!
A variable that holds a value gets another one, in both runs the same.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env}

/-- The cell `l` holds `v`, and nothing else changed. -/
structure Stored (s s' : Array Value) (l : Nat) (v : Value) : Prop where
  size : s'.size = s.size
  new : s'[l]? = some v
  rest : ∀ k, k ≠ l → s'[k]? = s[k]?

theorem stored_set {s : Array Value} {l : Nat} {w v : Value} (cell : s[l]? = some w) : Stored s (s.set! l v) l v where
  size := by simp
  new := by
    have : l < s.size := by
      rcases Nat.lt_or_ge l s.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at cell; cases cell
    rw [get_set]; simp [this]
  rest k h := by rw [get_set]; simp [h]

theorem Stored.again {s s' s'' : Array Value} {l : Nat} {v w : Value} (a : Stored s s' l v) (b : Stored s' s'' l w) : Stored s s'' l w :=
  ⟨b.size.trans a.size, b.new, fun k h => (b.rest k h).trans (a.rest k h)⟩

theorem Stored.plain {s s' : Array Value} {l : Nat} {v : Value} (a : Stored s s' l v) (p : isStruct v = false → Plain v)
    (all : ∀ (k : Nat) w, s[k]? = some w → isStruct w = false → Plain w)
    (k : Nat) (w : Value) (e : s'[k]? = some w) : isStruct w = false → Plain w := by
  by_cases is : k = l
  · subst is; rw [a.new] at e; cases e; exact p
  · exact all k w (a.rest k is ▸ e)

/-- A cell that held no struct holds none after an assignment. -/
theorem Stored.grown {s s' : Array Value} {l : Nat} {v : Value} (a : Stored s s' l v) (no : isStruct v = false) (old : Loose s l) :
    Grown s s' := Grown.some (L := (· = l)) (fun k _ h => a.rest k h) fun _ e _ => by rw [e]; exact ⟨old, v, a.new, no⟩

/-- A variable that holds a value holds one after an assignment. -/
theorem set_full {x : Name} (k : h.full x = some true) : set x true h = h := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨y, c⟩ := p
    rw [full_cons] at k
    rw [set]
    split
    · rename_i e
      rw [e] at k
      obtain ⟨c, l, ps⟩ := c
      cases ps <;> cases k
      rfl
    · rename_i e
      rw [ite_eq_right e] at k
      rw [ih k]

/-- The memory once the variable `x`, which holds a value, gets another one. -/
theorem Moves.write {s S s' S' : Array Value} (sc : Scope s S h env) {x : Name} {b : Binding} (look : env.lookup x = some b)
    (k : h.full x = some true) (kept : Kept v) (a : Stored s s' b.ref.loc v) (a' : Stored S S' b.ref.loc v) : Moves h h env s S s' S' := by
  obtain ⟨b', look', -, -, -, mem, hx⟩ := sc.lookup k
  cases look'.symm.trans look
  have other := kept.1.plain.other
  have loose := sc.loose _ (held_sub sc _ (mem rfl))
  have g := a.grown other loose.1
  have g' := a'.grown other loose.2
  have scope := (sc.set look hx (sc.owns k look) true g g' (fun _ => ⟨v, kept, a.new, a'.new⟩) fun l ne hl => by
    obtain ⟨w, kw, e, e'⟩ := sc.same l hl
    exact ⟨w, kw, (a.rest l ne).trans e, (a'.rest l ne).trans e'⟩).1
  rw [set_full k] at scope
  exact ⟨scope, fun _ h => h, g, g', fun l _ no => a.rest l fun e => no (e ▸ mem rfl),
    fun l _ no => a'.rest l fun e => no (e ▸ mem rfl)⟩

/-- Both runs write the same value to a variable that holds one. -/
theorem simWrite (g : Good s S) (sc : Scope s.store S.store h env) {x : Name} {b : Binding} (look : env.lookup x = some b)
    (k : h.full x = some true) (kept : Kept v) :
    Sim t T (writeRef b.ref v) (fun _ => writeRef b.ref v) s S fun _ _ s' S' =>
      Moves h h env s.store S.store s'.store S'.store ∧ s'.store[b.ref.loc]? = some v ∧ S'.store[b.ref.loc]? = some v := by
  obtain ⟨b', w, at1, cell⟩ := sc.at1 k
  cases at1.look.symm.trans look
  have a : Stored s.store (s.store.set! b.ref.loc v) b.ref.loc v := stored_set cell
  have a' : Stored S.store (S.store.set! b.ref.loc v) b.ref.loc v := stored_set at1.cell
  refine Sim.apart (detWrite at1.path cell v).own (detWrite at1.path at1.cell v).det fun _ s' ⟨_, e⟩ => ?_
  have e := congrArg St.store e
  simp only at e
  rw [e]
  exact ⟨⟨g.output, g.system, a.size.trans (g.size.trans a'.size.symm), a.plain (fun _ => kept.1.plain) g.left, a'.plain (fun _ => kept.1.plain) g.right⟩,
    .write sc look k kept a a', a.new, a'.new⟩

end MojoGrimoire.Soundness.Ended
