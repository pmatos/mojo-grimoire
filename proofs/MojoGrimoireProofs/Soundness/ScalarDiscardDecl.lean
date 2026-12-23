import MojoGrimoireProofs.Soundness.ScalarCall
import MojoGrimoireProofs.Soundness.ListMethodRun
import MojoGrimoireProofs.Check.ListMethods
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ScalarCheckState
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ListLiteral

/-!
The typed discard `_: T = e` of the fragment binds nothing (#401). It runs
as `_ = e`: a place is only located, and any other value is evaluated and
destroyed. `_: T` without a value runs nothing. Its check reads the state:
the scope keeps its names, and a list that a `pop` changes keeps its
frame.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open ScalarStmtCheck ScalarCheck

/-- A statement keeps its scope when it runs exactly as one that does. -/
theorem RunsStmt.ofSameExec {prog : Program} {res : Ty} {before after : List VarState} {live : Bool}
    {s s' : Stmt} (same : ∀ fuel env, execStmt prog fuel false env s = execStmt prog fuel false env s')
    (runs : RunsStmt prog res before after live s') : RunsStmt prog res before after live s := by
  intro fuel env m calls frame
  rw [same]
  exact runs fuel env m calls frame

/-- A successful check of `_: T = e` or `_: T`, for a type `T` that may be
declared, reads the state, and its value meets what its check gives. -/
theorem checkedDiscardDecl {prog : Program} {sig : FunDecl} {s s' : Check.State} {t : Ty}
    {init : Option Expr} {Q : Expr → Prop} (known : (t == .unknown) = false)
    (visible : rejectTypeName prog t = pure ()) (declarable : declarableTy prog t = true)
    (value : ∀ e, init = some e → CheckReads (checkInitValue prog t e (checkExprAs prog true e)) s (fun _ => Q e))
    (ok : (checkSimple prog sig (.decl "_" t init)).run s = .ok ((), s')) :
    s' = {s with changes := s'.changes} ∧ ∀ e, init = some e → Q e := by
  have reads : CheckReads (checkDiscardDecl prog t init) s (fun _ => ∀ e, init = some e → Q e) := by
    cases init with
    | none =>
      unfold checkDiscardDecl
      simp only [known, Bool.false_eq_true, ↓reduceIte, visible, declarable, pure_bind]
      exact CheckReads.pure _ (by intro e h; cases h)
    | some e =>
      unfold checkDiscardDecl
      simp only [visible, declarable, ↓reduceIte, pure_bind]
      exact (value e rfl).weaken fun _ h e' eq => by cases eq; exact h
  simp only [checkSimple, beq_self_eq_true, ↓reduceIte] at ok
  exact reads s.changes () s' ok

end MojoGrimoire.Soundness
