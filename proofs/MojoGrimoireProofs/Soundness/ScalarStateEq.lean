import MojoGrimoire.Check.State
import MojoGrimoire.Core.Equality

/-!
The executable loop checker skips its second body check when the joined
head compares equal to the incoming state. The comparison implies
equality of the complete lists of local variables, references bound with
`ref` included.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Boolean equality of the steps of a changed part is equality. -/
instance : LawfulBEq ShapeStep where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | contradiction | exact congrArg _ (eq_of_beq (α := Name) h)
  rfl {a} := by cases a <;> first | rfl | exact beq_self_eq_true (α := Name) _

/-- Boolean equality of two ways a variable is held is equality. -/
theorem accessEqOfBeq {a b : Access} (h : (a == b) = true) : a = b := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  cases a with
  | alias os m s t =>
    cases b with
    | alias os' m' s' t' =>
      change ((os == os') && ((m == m') && ((s == s') && (t == t')))) = true at h
      haveI : LawfulBEq Shape := inferInstance
      simp at h
      simp [h]
    | _ => contradiction
  | iteratorArray os =>
    cases b with
    | iteratorArray os' =>
      change (os == os') = true at h
      rw [eq_of_beq h]
    | _ => contradiction
  | _ => cases b <;> first | rfl | contradiction

/-- Boolean equality of variables identifies their name, type, the way
they are held and every list of initialized, moved, held or built parts. -/
theorem eqVarOfBeq {v w : VarState} (eq : (v == w) = true) : v = w := by
  cases v with
  | mk x t a uninit moved held touched pieces =>
    cases w with
    | mk y u b uninit' moved' held' touched' pieces' =>
      change ((x == y) && ((t == u) && ((a == b) &&
        ((uninit == uninit') && ((moved == moved') && ((held == held') && ((touched == touched') && pieces == pieces'))))))) = true at eq
      simp only [Bool.and_eq_true_iff] at eq
      obtain ⟨name, type, sameAccess, sameUninit, sameMoved, sameHeld, sameTouched, samePieces⟩ := eq
      have sameType : t = u := eq_of_beq type
      cases sameType
      cases accessEqOfBeq sameAccess
      simp_all

/-- A checker state comparing equal to another has exactly the same local
variables. The checker's other metadata need not be inspected. -/
theorem eqVarsOfBeq {s r : Check.State} (eq : (s == r) = true) : s.vars = r.vars := by
  have vars : (s.vars == r.vars) = true := by
    cases s; cases r
    exact (Bool.and_eq_true_iff.mp eq).1
  suffices same : ∀ {xs ys : List VarState}, (xs == ys) = true → xs = ys from same vars
  intro xs
  induction xs with
  | nil => intro ys eq; cases ys <;> first | rfl | contradiction
  | cons x tail ih =>
    intro ys eq
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.cons_beq_cons] at eq
      obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp eq
      rw [eqVarOfBeq one, ih rest]

end MojoGrimoire.Soundness
