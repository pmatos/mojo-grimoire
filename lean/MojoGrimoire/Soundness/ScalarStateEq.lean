import MojoGrimoire.Soundness.ScalarCheckState

/-!
The executable loop checker skips its second body check when the joined
head compares equal to the incoming state. On a scalar frame the
comparison implies equality of the complete lists of local variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Boolean equality with a scalar variable identifies its name,
constructor and every list of initialized, moved, held or built parts. -/
theorem eqScalarVarOfBeq {v w : VarState} (access : ScalarAccess w.access)
    (scalar : w.ty = .int ∨ w.ty = .bool) (eq : (v == w) = true) : v = w := by
  cases v with
  | mk x t a uninit moved held touched pieces =>
    cases w with
    | mk y u b uninit' moved' held' touched' pieces' =>
      change b = .owned ∨ b = .readOnly ∨ b = .mutable at access
      change u = .int ∨ u = .bool at scalar
      change ((x == y) && ((t == u) && ((a == b) &&
        ((uninit == uninit') && ((moved == moved') && ((held == held') && ((touched == touched') && pieces == pieces'))))))) = true at eq
      simp only [Bool.and_eq_true_iff] at eq
      obtain ⟨name, type, sameAccess, sameUninit, sameMoved, sameHeld, sameTouched, samePieces⟩ := eq
      have sameType : t = u := by
        rcases scalar with rfl | rfl <;> cases t <;> first | rfl | contradiction
      have sameAccess : a = b := by
        rcases access with rfl | rfl | rfl <;> cases a <;> first | rfl | contradiction
      cases sameType
      cases sameAccess
      simp_all

/-- A checker state comparing equal to a scalar state has exactly the
same local variables. The checker's other metadata need not be inspected. -/
theorem eqScalarVarsOfBeq {s r : Check.State} (scalar : ScalarVars r.vars)
    (eq : (s == r) = true) : s.vars = r.vars := by
  have vars : (s.vars == r.vars) = true := by
    cases s; cases r
    exact (Bool.and_eq_true_iff.mp eq).1
  suffices same : ∀ {xs ys : List VarState}, (∀ v ∈ ys, ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool)) →
      (xs == ys) = true → xs = ys from same scalar.access vars
  intro xs
  induction xs with
  | nil => intro ys _ eq; cases ys <;> first | rfl | contradiction
  | cons x tail ih =>
    intro ys scalar eq
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.cons_beq_cons] at eq
      obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp eq
      obtain ⟨access, ty⟩ := scalar y (.head _)
      rw [eqScalarVarOfBeq access ty one, ih (fun v mem => scalar v (.tail _ mem)) rest]

end MojoGrimoire.Soundness
