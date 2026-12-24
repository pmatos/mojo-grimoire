import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Check.KeepFragments
import MojoGrimoireProofs.Check.InitializerEntry

/-!
The checker locates the calls that return references in a statement before
it checks the statement. No expression of the shared fragment holds such a
call, so nothing precedes the check of a statement of the fragment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {L R : List Name} {P : List (Name × Ty)}

/-- No place of an expression of the fragment is located by a call. -/
theorem opExpr_refs {e : Expr} (h : opExpr prog P e = true) (tail : List (Name × Expr)) : e.refCalls tail = tail :=
  Untouched.plainExpr_refs e (Untouched.opExpr_plain _ _ _ h) tail

/-- Nor is one in a list of such expressions. -/
theorem refCallsIn_none {es : List Expr} (each : ∀ e ∈ es, ∀ tail, e.refCalls tail = tail) (tail : List (Name × Expr)) :
    refCallsIn es tail = tail := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rw [refCallsIn, ih fun a mem => each a (.tail _ mem)]
    exact each e (.head _) tail

/-- A list change locates its list by name. -/
theorem opListPop_refs {e : Expr} (h : opListPop prog L R P e = true) (tail : List (Name × Expr)) :
    e.refCalls tail = tail := by
  unfold opListPop at h
  split at h
  · rfl
  · simp only [Bool.and_eq_true] at h
    exact opExpr_refs h.1.2 tail
  · cases h

/-- Appending to a list locates the list by name, too. -/
theorem opListMutation_refs {e : Expr} (h : opListMutation prog L R P e = true) (tail : List (Name × Expr)) :
    e.refCalls tail = tail := by
  unfold opListMutation at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact opExpr_refs h.1.2 tail
  · exact opListPop_refs h tail

/-- A statement of the fragment holds no call that locates a place. -/
theorem opStmt_refs {s : Stmt} (h : opStmt prog L R P s = true) : s.refCalls = [] := by
  have lists {u : Ty} {es : List Expr} (each : ∀ e ∈ es, opExpr prog P e = true) :
      (Expr.list u es).refCalls [] = [] := refCallsIn_none (fun e mem => opExpr_refs (each e mem)) []
  match s, h with
  | .pass, _ | .ret none, _ | .decl _ _ none, _ => rfl
  | .refDecl x (.place (.var y)), _ => rfl
  | .expr e, h =>
    simp only [opStmt, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => opExpr_refs h.1 []) fun h => opListMutation_refs h []
  | .ret (some e), h =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact opExpr_refs h.1 []
  | .decl x t (some e), h =>
    rcases (opStmt_decl h).2 with ⟨-, literal | blank⟩ | ⟨-, -, expr⟩
    · obtain ⟨u, es, rfl, eq, -, -, each⟩ := opListInit_parts literal
      cases eq
      exact lists (u := u.list) each
    · obtain ⟨u, -, eq, -⟩ := opBlankListDecl_parts blank
      cases eq
    · exact (expr e rfl).elim (fun h => opExpr_refs h.1 []) fun h => opListPop_refs h []
  | .assign (.var x) e, h =>
    simp only [opStmt, Bool.or_eq_true, Bool.and_eq_true] at h
    change e.refCalls [] = []
    rcases h.2 with plain | ⟨-, special⟩
    · exact opExpr_refs plain.1 []
    · split at special
      · obtain ⟨u, es, rfl, -, -, each⟩ := opListLiteralValue_parts special
        exact lists each
      · exact opListPop_refs special []
  | .assign (.index (.var x) i) e, h =>
    simp only [opStmt, Bool.and_eq_true] at h
    change i.refCalls (e.refCalls []) = []
    rw [opExpr_refs h.1.2, opExpr_refs h.1.1.1.2]
  | .print args, h =>
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true] at h
    refine refCallsIn_none (fun e mem tail => ?_) []
    rcases opPrintExpr_iff.mp (h e mem).1 with plain | ⟨text, rfl⟩
    · exact opExpr_refs plain tail
    · rfl
  | .ifElse c yes no, h =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact opExpr_refs h.1.1.1 []
  | .whileLoop c body, h =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact opExpr_refs h.1.1 []

/-- A condition of the fragment is not the head of a guarded block. -/
theorem opExpr_unguarded {c : Expr} (h : opExpr prog P c = true) : guardedHead c = false := by
  unfold guardedHead
  split
  · exact absurd (opArg_ordinary (opArg_of_expr h)).block (by decide +kernel)
  · exact absurd (opArg_ordinary (opArg_of_expr h)).standard (by decide +kernel)
  · exact absurd (opArg_ordinary (opArg_of_expr h)).block (by decide +kernel)
  · exact absurd (opArg_ordinary (opArg_of_expr h)).standard (by decide +kernel)
  · cases c <;> first | rfl | (simp [opExpr] at h; done)

/-- A condition of the fragment is no test of an error's type. -/
theorem opExpr_uncaught {c : Expr} (h : opExpr prog P c = true) (ts : List Expr) : c ≠ .call "$catch" ts := by
  rintro rfl
  exact absurd (opArg_ordinary (opArg_of_expr h)).standard (by decide +kernel)

/-- An operator expression does not head the cases of a `match`. -/
theorem opExpr_single {c : Expr} (h : opExpr prog P c = true) : (c == casesHead) = false :=
  Bool.eq_false_iff.mpr fun same => by
    rw [(Expr.beq_iff _ _).mp same] at h
    exact absurd (opArg_ordinary (opArg_of_expr h)).block (by decide +kernel)

end MojoGrimoire.Soundness
