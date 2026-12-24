import MojoGrimoireProofs.Soundness.Ended.Simulation

/-!
Computations that read and change nothing of the machine (`Still`), which both runs do alike.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp

variable {α β : Type} {t T : Thunk (List Name)} {s S : St} {R : RetPost}

/-- A computation that reads and changes nothing of the machine: it gives a result that meets `P`, or an
error that no part of a program catches. -/
def Still (x : EvalM α) (P : α → Prop) : Prop :=
  ∃ r : Except Signal α, (∀ m, x.solo m = (r, m)) ∧ (∀ e, r = .error e → Hard e) ∧ ∀ a, r = .ok a → P a

theorem Still.pure {a : α} {P : α → Prop} (h : P a) : Still (pure a : EvalM α) P :=
  ⟨.ok a, fun _ => rfl, by simp, by simpa using h⟩

theorem Still.throw {e : Signal} {P : α → Prop} (h : Hard e) : Still (throw e : EvalM α) P :=
  ⟨.error e, fun _ => rfl, by simpa using h, by simp⟩

theorem Still.fail {P : α → Prop} (e : RunError) (hard : Hard (.error e) := by trivial) : Still (Interp.fail e : EvalM α) P := .throw hard

theorem Still.stuck {P : α → Prop} (w : String) : Still (Interp.stuck w : EvalM α) P := .throw trivial

theorem Still.bind {x : EvalM α} {f : α → EvalM β} {P : α → Prop} {Q : β → Prop} (h : Still x P)
    (next : ∀ a, P a → Still (f a) Q) : Still (x >>= f) Q := by
  obtain ⟨r, run, hard, ok⟩ := h
  cases r with
  | error e => exact ⟨.error e, fun m => by rw [runReadBind, run], fun e h => hard _ (by cases h; rfl), by simp⟩
  | ok a =>
    obtain ⟨r, run', rest⟩ := next a (ok a rfl)
    exact ⟨r, fun m => by rw [runReadBind, run]; exact run' m, rest⟩

/-- Both runs compute the same. -/
theorem Sim.still {x : EvalM α} {P : α → Prop} {Q : Post α α} (g : Good s S) (h : Still x P)
    (next : ∀ a, (∀ m, x.solo m = (.ok a, m)) → P a → Q a a s S) : Sim t T x (fun _ => x) s S Q R := by
  obtain ⟨r, run, hard, meets⟩ := h
  intro d
  refine ⟨0, ?_⟩
  rw [run]
  cases r with
  | ok a => exact .ok g (next a run (meets a rfl)) fun _ _ _ _ => run _
  | error e => exact .hard (hard e rfl) fun _ _ _ _ => ⟨_, run _, g.output, g.system⟩

end MojoGrimoire.Soundness.Ended
