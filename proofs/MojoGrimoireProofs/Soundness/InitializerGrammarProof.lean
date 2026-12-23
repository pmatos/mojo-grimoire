import MojoGrimoireProofs.Soundness.InitializerGrammar
import MojoGrimoireProofs.Soundness.InitializerBody

/-!
From membership in the shared grammar to the proof rules for initializer
bodies. The assumption about ordinary functions is needed only for calls
and scalar expressions that may contain calls.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {e : Expr} {t : Ty} {p : Place} {args : List Expr}

theorem initializerParams_parts (h : initializerParams prog ps = true) :
    ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false := by
  simpa [initializerParams] using h

theorem initializerActuals_fields (h : initializerActuals args ps = true) :
    ∀ a prm, (a, prm) ∈ args.zip ps → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g) := by
  intro a prm mem conv q g eq
  have arg := List.all_eq_true.mp h (a, prm) mem
  simp [eq, conv] at arg

mutual
theorem initializerExpr_parts : ∀ {a : Expr}, initializerExpr prog name ps a = true →
    InitializerExpr prog name ps a
  | .int k, _ => .int k
  | .bool b, _ => .bool b
  | .place (.var x), h => .var (by simpa [initializerExpr] using h)
  | .place (.field ..), h => .field h
  | .unary _ a, h => .unary (initializerExpr_parts (a := a) h)
  | .binary _ a b, h => by
    simp only [initializerExpr, Bool.and_eq_true] at h
    exact .binary (initializerExpr_parts h.1) (initializerExpr_parts h.2)
  | .call f args, h => by
    simp only [initializerExpr, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.any_eq_true] at h
    obtain ⟨⟨⟨other, free⟩, fd, found, fields, forwards⟩, each⟩ := h
    exact .call other free found (initializerActuals_fields fields) (initializerArgs_parts each) forwards
  | .place (.index ..), h | .place (.transferred _), h | .copy _, h | .transfer _, h | .method .., h
  | .str _, h | .list .., h | .listInit .., h | .withDrops .., h | .temp .., h => by cases h

theorem initializerArgs_parts : ∀ {es : List Expr}, initializerArgs prog name ps es = true →
    ∀ a ∈ es, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a
  | [], _ => by simp
  | a :: rest, h => by
    simp only [initializerArgs, Bool.and_eq_true] at h
    intro b mem
    rcases List.mem_cons.mp mem with eq | other
    · rw [eq]
      intro scalar
      exact initializerExpr_parts (by simpa only [scalar, Bool.or_false] using h.1)
    · exact initializerArgs_parts h.2 b other
end

theorem initializerAtom_parts (h : initializerAtom ps t e = true) : InitializerAtom ps e t := by
  rw [initializerAtom.eq_def] at h
  split at h
  · rw [eq_of_beq h]
    exact .int _
  · rw [eq_of_beq h]
    exact .bool _
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨prm, mem, ⟨⟨rfl, rfl⟩, sc⟩⟩ := h
    exact .param mem sc
  · cases h

end MojoGrimoire.Soundness
