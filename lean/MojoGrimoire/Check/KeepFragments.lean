import MojoGrimoire.Check.KeepBlock
import MojoGrimoire.Soundness.StructFragment
import MojoGrimoire.Soundness.StructFunctions

/-!
The operands of the soundness fragments are plain: those of the scalar
fragment, of the fragment of list locals, of the operand grammar shared by
the fragments of struct parameters, and of the fragment of read-only struct
parameters. So are the initializers of their declarations, a list literal
included.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 apply
the statement induction of `MojoGrimoire.Check.KeepBlock` to these
bodies through this module.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core MojoGrimoire.Soundness StructFunctions

mutual
theorem scalarExpr_plain : (e : Expr) → scalarExpr e = true → plainExpr e = true
  | .int _, _ | .bool _, _ | .place (.var _), _ => rfl
  | .call _ args, h => by
    simp only [scalarExpr] at h
    simp only [plainExpr]
    exact scalarArgs_plain args h
  | .unary _ a, h => by
    simp only [scalarExpr] at h
    simp only [plainExpr]
    exact scalarExpr_plain a h
  | .binary _ a b, h => by
    simp only [scalarExpr, Bool.and_eq_true] at h
    simp only [plainExpr, Bool.and_eq_true]
    exact ⟨scalarExpr_plain a h.1, scalarExpr_plain b h.2⟩
  | .place (.field ..), h | .place (.index ..), h | .place (.transferred _), h | .str _, h
  | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h | .withDrops .., h
  | .temp .., h => by simp [scalarExpr] at h

theorem scalarArgs_plain : (es : List Expr) → scalarArgs es = true → plainArgs es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [scalarArgs, Bool.and_eq_true] at h
    simp only [plainArgs, Bool.and_eq_true]
    exact ⟨scalarExpr_plain e h.1, scalarArgs_plain es h.2⟩
end

theorem placeRoot_plain : (p : Place) → (x : Name) → placeRoot p = some x → plainPlace p = true
  | .var _, _, _ => rfl
  | .field q _, x, h => by
    simp only [plainPlace]
    exact placeRoot_plain q x h
  | .index .., _, h | .transferred _, _, h => by simp [placeRoot] at h

theorem fieldRead_plain {prog : Program} {P : List (Name × Ty)} :
    (p : Place) → fieldRead prog P p = true → plainPlace p = true
  | .field q f, h => by
    cases root : placeRoot q with
    | none => simp [fieldRead, placeRoot, root] at h
    | some x => exact placeRoot_plain (.field q f) x root
  | .var _, _ => rfl
  | .index .., h | .transferred _, h => by simp [fieldRead] at h

theorem readsField_plain {prog : Program} {P : List (Name × Ty)} :
    (p : Place) → readsField prog P p = true → plainPlace p = true
  | .field q f, h => by
    cases root : fieldRoot q with
    | none => simp [readsField, fieldRoot, root] at h
    | some x => exact placeRoot_plain (.field q f) x (by rw [← fieldRoot_eq]; exact root)
  | .var _, _ => rfl
  | .index .., h | .transferred _, h => by simp [readsField] at h

mutual
theorem opExpr_plain (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → opExpr prog P e = true → plainExpr e = true
  | .int _, _ | .bool _, _ | .place (.var _), _ => rfl
  | .place (.index q i), h => by
    cases q with
    | var x =>
      simp only [opExpr, Bool.and_eq_true] at h
      simp only [plainExpr, plainPlace, Bool.true_and]
      exact opExpr_plain prog P i h.2
    | _ => simp [opExpr, fieldRead] at h
  | .place (.field q f), h => by
    simp only [opExpr] at h
    exact fieldRead_plain _ h
  | .place (.transferred _), h => by simp [opExpr, fieldRead] at h
  | .call _ args, h => by
    simp only [opExpr, Bool.and_eq_true] at h
    simp only [plainExpr]
    exact opArgs_plain prog P args h.2
  | .unary _ a, h => by
    simp only [opExpr] at h
    simp only [plainExpr]
    exact opExpr_plain prog P a h
  | .binary _ a b, h => by
    simp only [opExpr, Bool.and_eq_true] at h
    simp only [plainExpr, Bool.and_eq_true]
    exact ⟨opExpr_plain prog P a h.1, opExpr_plain prog P b h.2⟩
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h => by simp [opExpr] at h

theorem opArgs_plain (prog : Program) (P : List (Name × Ty)) :
    (es : List Expr) → opArgs prog P es = true → plainArgs es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [opArgs, Bool.and_eq_true] at h
    simp only [plainArgs, Bool.and_eq_true]
    refine ⟨?_, opArgs_plain prog P es h.2⟩
    have first := h.1
    cases e with
    | call f args =>
      simp only [opArg] at first
      split at first
      · simp only [Bool.and_eq_true] at first
        simp only [plainExpr]
        exact opArgs_plain prog P args first.2
      · simp only [opExpr, Bool.and_eq_true] at first
        simp only [plainExpr]
        exact opArgs_plain prog P args first.2
    | _ => simp only [opArg] at first; exact opExpr_plain prog P _ first
end

mutual
theorem fieldExpr_plain (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldExpr prog P e = true → plainExpr e = true
  | .int _, _ | .bool _, _ | .place (.var _), _ => rfl
  | .place (.field q f), h => by
    simp only [fieldExpr] at h
    exact readsField_plain _ h
  | .place (.index ..), h | .place (.transferred _), h => by simp [fieldExpr, readsField] at h
  | .call _ args, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [plainExpr]
    exact fieldArgs_plain prog P args h.2
  | .unary _ a, h => by
    simp only [fieldExpr] at h
    simp only [plainExpr]
    exact fieldExpr_plain prog P a h
  | .binary _ a b, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [plainExpr, Bool.and_eq_true]
    exact ⟨fieldExpr_plain prog P a h.1, fieldExpr_plain prog P b h.2⟩
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h => by simp [fieldExpr] at h

theorem fieldArgs_plain (prog : Program) (P : List (Name × Ty)) :
    (es : List Expr) → fieldArgs prog P es = true → plainArgs es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp only [plainArgs, Bool.and_eq_true]
    refine ⟨?_, fieldArgs_plain prog P es h.2⟩
    have first := h.1
    cases e with
    | call f args =>
      simp only [fieldArg] at first
      split at first
      · simp only [Bool.and_eq_true] at first
        simp only [plainExpr]
        exact fieldArgs_plain prog P args first.2
      · simp only [fieldExpr, Bool.and_eq_true] at first
        simp only [plainExpr]
        exact fieldArgs_plain prog P args first.2
    | _ => simp only [fieldArg] at first; exact fieldExpr_plain prog P _ first
end

/-- An initializer each of whose values is plain. -/
theorem plainInit_of_all {p : Expr → Bool} (each : ∀ e, p e = true → plainExpr e = true) :
    (init : Option Expr) → init.all p = true → plainInit init = true
  | none, _ => rfl
  | some e, h => by
    simp only [plainInit, Bool.or_eq_true]
    exact Or.inl (each e (by simpa using h))

/-- A list literal of plain elements. -/
theorem plainInit_literal {u : Ty} {es : List Expr} (each : ∀ e ∈ es, plainExpr e = true) :
    plainInit (some (.list (.list u) es)) = true := by
  simp only [plainInit, plainLiteral, plainExpr, Bool.false_or]
  exact (plainArgs_iff es).mpr each

theorem listInit_plain (prog : Program) (t : Ty) (init : Option Expr) (h : listInit prog t init = true) :
    plainInit init = true := by
  unfold listInit at h
  split at h
  · have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    exact plainInit_literal fun e mem => scalarExpr_plain e (Bool.and_eq_true_iff.mp (each e mem)).1
  · cases h

theorem opListInit_plain (prog : Program) (L : List Name) (P : List (Name × Ty)) (t : Ty)
    (init : Option Expr) (h : opListInit prog L P t init = true) : plainInit init = true := by
  unfold opListInit at h
  split at h
  · have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    exact plainInit_literal fun e mem => opExpr_plain prog P e (Bool.and_eq_true_iff.mp (each e mem)).1
  · cases h

end MojoGrimoire.Check.Untouched
