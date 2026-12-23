import MojoGrimoireProofs.Check.ElaborationDropLeaves

/-!
The type of an operand found from its form (`operandTy`), at an
expression and at a wrapping of it, in two states of the same shape. The
form looks through releases and reads only the declared types of places
and whether a variable hides a function, so it gives the same result, a
failure included, and changes neither state (`Mirror`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- `act'` in `lowered` gives what `act` gives in `s`, a failure included,
and neither changes its state. -/
def Mirror {α : Type} (act act' : CheckM α) (s lowered : State) : Prop :=
  act'.run lowered = (act.run s).map (fun x => (x.1,lowered)) ∧ ∀ a mid, act.run s = .ok (a,mid) → mid = s

theorem Mirror.pure {α : Type} (a : α) (s lowered : State) :
    Mirror (Pure.pure a : CheckM α) (Pure.pure a) s lowered := ⟨rfl,fun _ _ run => by cases run; rfl⟩

theorem Mirror.bind {α β : Type} {act act' : CheckM α} {k k' : α → CheckM β} {s lowered : State}
    (h : Mirror act act' s lowered) (next : ∀ a, Mirror (k a) (k' a) s lowered) :
    Mirror (act >>= k) (act' >>= k') s lowered := by
  obtain ⟨low,stays⟩ := h
  cases hs : act.run s with
  | error e =>
    rw [hs] at low
    refine ⟨?_,fun a mid run => ?_⟩
    · rw [StateT.run_bind,StateT.run_bind,low,hs]; rfl
    · rw [StateT.run_bind,hs] at run; cases run
  | ok pair =>
    obtain ⟨a,m⟩ := pair
    have e := stays a m hs
    subst e
    rw [hs] at low
    obtain ⟨lowK,staysK⟩ := next a
    refine ⟨?_,fun b mid run => ?_⟩
    · rw [StateT.run_bind,StateT.run_bind,low,hs]; exact lowK
    · rw [bind_value hs] at run; exact staysK b mid run

theorem Mirror.ite {α : Type} (c : Prop) [Decidable c] {x y x' y' : CheckM α} {s lowered : State}
    (yes : c → Mirror x x' s lowered) (no : ¬c → Mirror y y' s lowered) :
    Mirror (if c then x else y) (if c then x' else y') s lowered := by
  by_cases h : c
  · rw [ite_eq_left h,ite_eq_left h]; exact yes h
  · rw [ite_eq_right h,ite_eq_right h]; exact no h

theorem WrapsList.length {es es' : List Expr} : WrapsList es es' → es'.length = es.length
  | .nil => rfl
  | .cons _ rest => by simp only [List.length_cons,rest.length]

/-- A branch on whether a variable hides a name. -/
theorem mirror_hidden {α : Type} {s lowered : State} (same : Same s lowered) (f : Name) {x y : CheckM α}
    (hx : Mirror x x s lowered) (hy : Mirror y y s lowered) :
    Mirror (do if (← findVar f).isSome then x else y) (do if (← findVar f).isSome then x else y) s lowered := by
  have hs : (findVar f).run s = .ok (s.vars.find? (·.name == f),s) := rfl
  have hl : (findVar f).run lowered = .ok (lowered.vars.find? (·.name == f),lowered) := rfl
  have agree : (lowered.vars.find? (·.name == f)).isSome = (s.vars.find? (·.name == f)).isSome := by
    have := congrArg Option.isSome (same.access f)
    simpa [visible] using this.symm
  refine ⟨?_,fun a mid run => ?_⟩
  · rw [bind_value hs,bind_value hl,agree]
    split
    · exact hx.1
    · exact hy.1
  · rw [bind_value hs] at run
    split at run
    · exact hx.2 a mid run
    · exact hy.2 a mid run

end MojoGrimoire.Check.TypeCleanup
