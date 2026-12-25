import MojoGrimoireProofs.Soundness.Ended.Discards
import MojoGrimoireProofs.Soundness.Ended.FieldStep

/-!
The assignment of a field, from what the check says of it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' : Held} {env : Env} {q : Program} [NoCopies q] {κ : Ctx} {p : Place} {a : Parts}

omit [NoCopies q] in
theorem made_other {c : Name} {e : Expr} (acc : made q h c e = some h') (p : Place) : assignsSelf p e = false ∧ assignsSelf p (stripExpr e) = false := by
  obtain ⟨args, is, named, strip⟩ := made_shape acc
  rw [strip]
  cases is <;> refine ⟨?_, rfl⟩
  · rfl
  · rename_i pre early post
    have call : assignsSelf p (.call c args) = false := rfl
    unfold assignsSelf
    split
    · rename_i same
      cases same
      rw [call, Bool.and_false]
    · rename_i same; cases same
    · rename_i same; cases same
    · rfl

/-- The assignment of a field that the check accepts. -/
theorem fieldCase {n : Nat} (E : ∀ m ≤ n, ExprOk q m) (M : ∀ m < n, MadeOk q m) {p : Place} {f : Name} {e : Expr} {x : After} {muts : Exit}
    (k : stmt q muts h (.assign (.field p f) e) = some x) (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (fr : Frame κ s.store S.store) :
    stripPlace (.field p f) = .field p f ∧ Sim t T (execStmt q (n + 1) false env (.assign (.field p f) e))
      (fun N => execStmt (stripProgram q) (N + 1) false env (.assign (.field p f) (stripExpr e))) s S
      (Left κ x env s.store S.store) (Back κ s.store S.store) := by
  rw [stmt.eq_def] at k
  cases un : e.unmade? (.field p f) with
  | some r => simp [Stmt.unmade?, un] at k
  | none =>
  have un : (Stmt.assign (.field p f) e).unmade? = none := by simp [Stmt.unmade?, un]
  simp only [un, Option.bind_eq_some_iff] at k
  obtain ⟨a, is, k⟩ := k
  refine ⟨(at_same (fun _ => Pure.pure 0) (fun _ => Pure.pure ⟨0, []⟩) is).1, ?_⟩
  split at k
  · cases k
  rename_i ok
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨-, moves⟩, ok⟩ := ok
  split at k
  · rename_i full
    have whole {w : Value} (fits : Fits ((Parts.leaf full).all true) w) : Whole q w := .leaf (by simpa [Parts.all, Fits] using fits)
    split at k
    · rename_i self
      obtain rfl : e = .place (.field p f) := (Expr.beq_iff _ _).mp self
      split at k
      · rename_i self
        simp only [Bool.and_eq_true] at self
        obtain ⟨rfl, self⟩ := self
        exact fieldSelf moves is self k g sc i fr
      · cases k
    · split at k
      · cases k
      rename_i no
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at no
      obtain ⟨h₁, kv, k⟩ := Option.bind_eq_some_iff.mp k
      exact fieldStep moves is no.1 no.2 un (by simp [Stmt.unmade?, (value_bare kv).unmade]) ok whole k sc i fr ((valueStep E kv g sc).mono (fun _ _ _ _ _ ⟨e, fl, m⟩ =>
        ⟨e, by simpa [Parts.all, Fits] using fl.kept, m⟩) fun _ _ _ _ _ b => b)
  · obtain ⟨c, -, k⟩ := Option.bind_eq_some_iff.mp k
    split at k
    · cases k
    rename_i parts
    have parts : structParts q c = some (a.all true) := by simpa using parts
    obtain ⟨h₁, kv, k⟩ := Option.bind_eq_some_iff.mp k
    have whole {w : Value} (fits : Fits (a.all true) w) : Whole q w := partsOf_whole parts fits
    have no := made_other kv (.field p f)
    have un' : (Stmt.assign (.field p f) (stripExpr e)).unmade? = none := by
      obtain ⟨_, -, -, strip⟩ := made_shape kv
      rw [strip]; rfl
    exact fieldStep moves is no.1 no.2 un un' ok whole k sc i fr ((madeValue M kv parts g sc).mono (fun _ _ _ _ _ ⟨e, fits, m⟩ =>
        ⟨e, by rw [(whole fits).facts.2.2]; exact fits, m⟩) fun _ _ _ _ _ b => b)

end MojoGrimoire.Soundness.Ended
