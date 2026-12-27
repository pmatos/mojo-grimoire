import MojoGrimoireProofs.Check.ElaborationLivenessInput

/-!
Lifetime elaboration releases a slot once its value is dead. For any source place in the
list of slots live after an expression, the whole cleanup schedule contains
no equal target. The elaborator represents storage dependencies by its
canonical slots, including separate receiver fields in destructors. Temporary naming is included. The
proof follows short-circuit paths, deferred getters and index expressions,
using the complete cleanup traversal from the executable IR checker.
-/

namespace MojoGrimoire.Check.ExpressionLiveness

open MojoGrimoire.Core MojoGrimoire.Elab

theorem live_union_left (q : Place) (a b : List Place) (h : a.contains q = true) :
    (union a b).contains q = true := by simp [union, List.contains_append, h]

theorem absent_diff_of_absent (q : Place) (a b : List Place) (h : q ∉ a) : q ∉ diff a b := by simp [diff, h]

/-- A slot live after the call survives both pre- and post-operation
cleanup and is live while evaluating the operands. -/
theorem opDrops_keeps (q : Place) (owned : List Place) (direct : List (List Place × Bool)) (after : List Place)
    (h : after.contains q = true) : let d := opDrops owned direct after
      q ∉ d.1 ∧ q ∉ d.2.1 ∧ d.2.2.contains q = true := by
  unfold opDrops
  dsimp only
  refine ⟨not_mem_outerOnly ?_, not_mem_outerOnly ?_, ?_⟩ <;>
    simp [union, List.contains_append, h]

theorem withDropsOf_keeps (q : Place) (e : Expr) (pre early post : List Place)
    (a : q ∉ pre) (b : q ∉ early) (c : q ∉ post) (inner : q ∉ exprDrops e) :
    q ∉ exprDrops (withDropsOf e pre early post) := by
  unfold withDropsOf
  split <;> simp [exprDrops, a, b, c, inner]

/-- A slot that dies before an operation, since an operand takes its value, is among those that die after it. -/
theorem mem_givenLast {prog : Program} {sl : Slots} {env : TyEnv} {e : Expr} {post : List Place} {q : Place}
    (h : q ∈ givenLast prog sl env e post) : q ∈ post := by
  unfold givenLast at h
  split at h
  · cases h
  · exact (List.mem_filter.mp h).1

theorem opAt_keeps (ctx : Ctx) (q : Place) (top : Bool) (src e : Expr) (used pre post inner moved : List Place)
    (a : q ∉ pre) (b : q ∉ post) (c : q ∉ exprDrops e) :
    q ∉ exprDrops (Elaborated.opAt ctx top src e used pre post inner moved).out := by
  have given : q ∉ givenLast ctx.prog ctx.sl ctx.env src (diff post moved) := fun mem => b (List.mem_filter.mp (mem_givenLast mem)).1
  have late : q ∉ (Elab.endDrops ctx top src e (diff post moved)).1 ∧ q ∉ (Elab.endDrops ctx top src e (diff post moved)).2 := by
    unfold Elab.endDrops
    constructor
    · cases top <;> simp [splitPost, diff, b]
    · dsimp only; split <;> cases top <;> simp [splitPost, diff, b]
  exact withDropsOf_keeps _ _ _ _ _ (fun mem => (List.mem_append.mp mem).elim (fun m => a (List.mem_filter.mp m).1) given) late.1 late.2 c

/-- A place cannot be chosen for cleanup if it is live afterward or absent
from the owned slots. The relative premise also handles nested subscript contexts. -/
abbrev Protected (q : Place) (owned after : List Place) := q ∉ owned ∨ after.contains q = true

theorem protected_union_left (q : Place) {owned : List Place} (a b : List Place) (h : Protected q owned a) :
    Protected q owned (union a b) := h.imp_right (live_union_left q a b)

theorem opDrops_protects (q : Place) (owned : List Place) (direct : List (List Place × Bool)) (after : List Place)
    (h : Protected q owned after) : let d := opDrops owned direct after
      q ∉ d.1 ∧ q ∉ d.2.1 ∧ Protected q owned d.2.2 := by
  rcases h with absent | live
  · unfold opDrops
    dsimp only
    haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
    have hc : owned.contains q = false := by
      rw [List.contains_eq_mem q owned]
      simp [absent]
    refine ⟨not_mem_outerOnly ?_, not_mem_outerOnly ?_, Or.inl absent⟩
    · intro hm
      obtain ⟨-, hp⟩ := List.mem_filter.mp hm
      have hown : owned.contains q = true := (Bool.and_eq_true_iff.mp hp).1
      rw [hc] at hown
      exact Bool.false_ne_true hown
    · intro hm
      exact absent (List.mem_filter.mp hm).1
  · obtain ⟨first, last, keep⟩ := opDrops_keeps q owned direct after live
    exact ⟨first, last, .inr keep⟩

end MojoGrimoire.Check.ExpressionLiveness
