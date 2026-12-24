import MojoGrimoireProofs.Check.ElaborationSignatureValidity
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted
import MojoGrimoireProofs.Check.ElaborationEntry
import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Elab.Elaborate
import MojoGrimoire.Soundness.Statement

/-!
Acceptance of a program with any number of functions checks the body of
each of them in the flow phase, whatever the recorded declaration order.
The body of a function is checked from the frame of its parameters, and
an accepted program has a `main` for the run to call. The type phase
records the missing return of every function, and acceptance requires
that there is none: a body whose end is reachable returns nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A loop that yields at every step it takes keeps a reflexive and
transitive relation from its start to its end, and keeps what each
element's step establishes, when the relation preserves it. -/
theorem forIn_yields {α σ ε : Type} (xs : List α) (f : α → σ → Except ε (ForInStep σ))
    (R : σ → σ → Prop) (D : α → σ → Prop) (refl : ∀ b, R b b)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (mono : ∀ {x b c}, D x b → R b c → D x c)
    (step : ∀ x ∈ xs, ∀ b r, f x b = .ok r → ∃ c, r = .yield c ∧ R b c ∧ D x c) :
    ∀ init s, forIn xs init f = .ok s → R init s ∧ ∀ x ∈ xs, D x s := by
  induction xs with
  | nil =>
    intro init s h
    cases h
    exact ⟨refl _, fun _ h => nomatch h⟩
  | cons x rest ih =>
    intro init s h
    rw [List.forIn_cons] at h
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at h
    | ok r =>
      obtain ⟨c, rfl, rc, dc⟩ := step x (List.mem_cons_self ..) init r hf
      simp only [hf, bind, Except.bind] at h
      obtain ⟨rs, ds⟩ := ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) c s h
      refine ⟨trans rc rs, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact mono dc rs
      · exact ds y hy

end MojoGrimoire.Soundness
