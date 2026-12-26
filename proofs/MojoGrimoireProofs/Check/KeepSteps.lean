import MojoGrimoireProofs.Check.KeepOps
import MojoGrimoireProofs.Check.KeepPlain
import MojoGrimoireProofs.Check.PrintCases

/-!
The combinators of a call and of an operator keep every variable record
when the checks they are given keep them: the check of a value passed to
a parameter, of an index, of a binary operation and of the cells that
`and` and `or` hold, and what a call does once its plain arguments are
checked.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem expect_readonly (t u : Ty) : ReadOnly (expect t u) := by
  unfold expect
  keep_steps

theorem rejectMissingGetter_readonly (prog : Program) (i : Expr) (t : Option Ty) : ReadOnly (rejectMissingGetter prog i t) := by
  unfold rejectMissingGetter
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (expect_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rejectMissingGetter_readonly _ _ _).observed)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply Preserves.resultCopyRetry)

theorem resultCopyLast_vars (e : Expr) (fit : Fit) (t : Ty) {check : Bool → CheckM Ty} {retry : CheckM Bool}
    (checked : ∀ r, SameVars (check r)) (retried : SameVars retry) :
    SameVars (resultCopyLast e fit t check retry) := by
  unfold resultCopyLast
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply resultCopyLast_vars)

theorem forM_checkPrintLiteralDrops_plain (prog : Program) {args : List Expr} (plain : plainArgs args = true) :
    args.forM (checkPrintLiteralDrops prog) = pure () := by
  induction args with
  | nil => rfl
  | cons e es ih =>
    simp only [plainArgs, Bool.and_eq_true] at plain
    show (do checkPrintLiteralDrops prog e; es.forM (checkPrintLiteralDrops prog)) = pure ()
    rw [checkPrintLiteralDrops_other prog fun t es pre early post => plainExpr_noDrops plain.1 _ _ _ _,
      ih plain.2]
    rfl

end MojoGrimoire.Check.Untouched
