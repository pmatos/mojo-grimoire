import MojoGrimoireProofs.Soundness.Ended.Cells
import MojoGrimoireProofs.Soundness.ScalarOperand

/-!
The elements of a list.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

/-- A program none of whose structs has a copy or a move initializer. -/
class NoCopies (prog : Program) : Prop where
  none : ownsInits prog true = false
  stay : ownsInits prog false = false

theorem Flat.list {es : Storage Value} {c : Nat} : Flat (.list es c) ↔ es.Counted ∧ ∀ v ∈ es.toList, Flat v := by
  rw [Flat]; simp

theorem Flat.initialized {v : Value} (h : Flat v) : v.initialized = true := by
  cases v with
  | list es c =>
    obtain ⟨counted, all⟩ := Flat.list.mp h
    have : es.holes = 0 := by
      rw [counted, List.countP_eq_zero]
      intro v hv
      have := (all v hv).initialized
      simp [Stored.hole, this]
    simp [Value.initialized, this]
  | _ => simp_all [Flat, Value.initialized]
termination_by sizeOf v
decreasing_by subst_vars; simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem hv; omega

/-- Acting on the elements of a sequence is acting on those of the list of them. -/
theorem storage_forM {α : Type} [Stored α] {m : Type → Type} [Monad m] [LawfulMonad m] (es : Storage α) (act : α → m Unit) :
    es.forM act = es.toList.forM act := by
  obtain ⟨steps, whole, done, next⟩ := forM_steps es.length fun i _ => act (es.elem i)
  have all : ∀ k (le : k ≤ es.length), steps k le = ((List.range' (es.length - k) k).map es.elem).forM act := by
    intro k
    induction k with
    | zero => intro _; rw [done]; rfl
    | succ k ih =>
      intro lt
      rw [next k lt, ih, List.range'_succ, show es.length - (k + 1) + 1 = es.length - k by omega,
        show es.length - k - 1 = es.length - (k + 1) by omega]
      rfl
  unfold Storage.forM
  rw [whole, all, Storage.toList_eq, List.range_eq_range', Nat.sub_self]

theorem mapM_pure {α β : Type} {f : α → EvalM β} {g : α → β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = pure (g x)) →
    xs.mapM f = pure (xs.map g)
  | [], _ => rfl
  | x :: xs, all => by
    rw [List.mapM_cons, all x (.head _), pure_bind, mapM_pure fun y hy => all y (.tail _ hy), pure_bind]; rfl

theorem forM_nothing {α : Type} {f : α → EvalM Unit} : ∀ {xs : List α}, (∀ x ∈ xs, f x = pure ()) → xs.forM f = pure ()
  | [], _ => rfl
  | x :: xs, all => by
    rw [List.forM, all x (.head _), pure_bind, forM_nothing fun y hy => all y (.tail _ hy)]

end MojoGrimoire.Soundness.Ended
