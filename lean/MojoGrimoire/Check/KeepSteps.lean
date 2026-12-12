import MojoGrimoire.Check.KeepOps
import MojoGrimoire.Check.KeepPlain
import MojoGrimoire.Check.PrintCases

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

theorem rejectMissingGetter_readonly (prog : Program) (t : Option Ty) : ReadOnly (rejectMissingGetter prog t) := by
  unfold rejectMissingGetter
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (expect_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rejectMissingGetter_readonly _ _).observed)

theorem Preserves.copyLastIfList {α view : Type} {observe : State → view} (base : Option Ty)
    {act : CheckM α} (check : Preserves observe act) : Preserves observe (copyLastIfList base act) := by
  unfold MojoGrimoire.Check.copyLastIfList
  split
  · exact Preserves.copyLast check
  · exact check

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply Preserves.copyLastIfList)

theorem resultCopyLast_vars (e : Expr) (fit : Fit) (t : Ty) {check : Bool → CheckM Ty} {retry : CheckM Bool}
    (checked : ∀ r, SameVars (check r)) (retried : SameVars retry) :
    SameVars (resultCopyLast e fit t check retry) := by
  unfold resultCopyLast
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply resultCopyLast_vars)

/-- A value converted to an expected type keeps the variables when its
check does: a function's name only looks the function up and
instantiates it. -/
theorem valueAt_vars (prog : Program) (t : Ty) (e : Expr) {value : CheckM Ty} (h : SameVars value) :
    SameVars (valueAt prog t e value) := by
  cases e with
  | funRef f =>
    unfold valueAt funRefTy
    keep_steps
  | _ => exact h

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply valueAt_vars)

/-- A value passed to a parameter keeps the variables when its checks do. -/
theorem passExprArg_vars (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr)
    {check : Bool → CheckM Ty} {mutableTransfer : CheckM Unit} (checked : ∀ r, SameVars (check r))
    (transferred : SameVars mutableTransfer) :
    SameVars (passExprArg prog fit callee prm e check mutableTransfer) := by
  rw [passExprArg_eq]
  keep_steps

/-- An index keeps the variables when its checks do. -/
theorem checkIndex_vars (prog : Program) (base : Option Ty) (i : Expr)
    (checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef i late target arg))
    (passed : ∀ fit callee prm load, SameVars (checkArg prog fit callee prm load i)) :
    SameVars (checkIndex prog base i) := by
  unfold checkIndex
  cases i <;> keep_steps

/-- A binary operation keeps the variables when the checks of its
operands and of its right operand's cells do. -/
theorem checkBinary_vars (prog : Program) (op : BinOp) (a b : Expr) {typeA typeB : CheckM Ty}
    {checkA checkB : Bool → CheckM Ty} {ownA : CheckM Unit} {argB : Fit → Param → CheckM Unit}
    {rightTemps : CheckM Ty → CheckM Ty} (typedA : SameVars typeA) (typedB : SameVars typeB) (ownedA : SameVars ownA)
    (checkedA : ∀ r, SameVars (checkA r)) (checkedB : ∀ r, SameVars (checkB r))
    (passedB : ∀ fit prm, SameVars (argB fit prm)) (cells : ∀ m, SameVars m → SameVars (rightTemps m)) :
    SameVars (checkBinary prog op a b typeA typeB checkA checkB ownA argB rightTemps) := by
  unfold checkBinary
  keep_steps

/-- The cells of a plain binary operation keep the variables when the
check of the operation does, for every check of its right operand that
keeps them. -/
theorem checkBinaryTemps_vars (prog : Program) (op : BinOp) {a b : Expr}
    {check : Bool → (CheckM Ty → CheckM Ty) → CheckM Ty} (clean : gettersHaveCleanup prog [a, b] = false)
    (rightClean : exprDrops b = [])
    (checked : ∀ delayed right, (∀ m, SameVars m → SameVars (right m)) → SameVars (check delayed right)) :
    SameVars (checkBinaryTemps prog (.binary op a b) check) := by
  unfold checkBinaryTemps
  dsimp only
  split
  · exact checked _ _ fun m kept => checkLogicTemps_vars prog op a b m kept rightClean
  · have ended : ∀ t, endDrops prog [] t = pure t := fun _ => rfl
    have whole := checked true id fun _ kept => kept
    simp only [finishGetterLoads_clean prog _ _ clean, List.append_nil, ended]
    keep_steps

/-- Once its plain arguments are checked, a call keeps the variables. -/
theorem finishCall_vars (prog : Program) (asRef late : Bool) (callee : Name) (sig : Signature)
    {args : List Expr} (plain : plainArgs args = true) (marks : List (List Place × Nat)) :
    SameVars (finishCall prog asRef late callee sig args marks) := by
  rw [finishCall_eq, finishGetterLoads_clean prog _ _ (plainArgs_clean prog args plain),
    plainArgs_literalDrops prog plain, plainArgs_consumed _ plain, List.forIn_nil]
  keep_steps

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
