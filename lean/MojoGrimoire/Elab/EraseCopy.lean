import MojoGrimoire.Elab.Operations
import MojoGrimoire.Core.Way

/-!
Erasing the copies of a cleanup (#1460). The explicit form of a `finally`
holds its cleanup once for each way out of its body
(`MojoGrimoire.Core.wayCopies`), and erasing the destructions makes one
block of them again, when they differ in nothing else.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- An `if` with the erased condition `c` and blocks `a` and `b`, or just `b`
when its condition names a way `w` and both blocks are the same. -/
def eraseCopy (w : Option Way) (c : Expr) (a b : List Stmt) : List Stmt :=
  if w.isSome && Stmt.beqList a b then b else [.ifElse c a b]

/-- An `if` whose condition names no way keeps both blocks. -/
@[simp] theorem eraseCopy_none (c : Expr) (a b : List Stmt) : eraseCopy none c a b = [.ifElse c a b] := by
  simp [eraseCopy]

/-- Destroying values around an operation leaves its wrapper, which names no way. -/
theorem wayOf_elabWrapped (ctx : Ctx) (w : Expr) (pre early post after held due : List Place) :
    wayOf (elabWrapped ctx w pre early post after held due).out = none := by
  cases w with
  | place p => cases p <;> simp only [elabWrapped, elemPlan, getterPlan, elemOut] <;> (repeat' split) <;> rfl
  | _ => simp only [elabWrapped] <;> (repeat' split) <;> rfl

/-- Elaborating the condition of an `if` keeps the way that it names. -/
theorem wayOf_elabExpr (ctx : Ctx) (c : Expr) (after : List Place) :
    wayOf (elabExpr ctx true c after).out = wayOf c := by
  cases c with
  | withDrops w => simp only [elabExpr]; exact wayOf_elabWrapped ..
  | binary op a b =>
    cases h : shortCircuit op a
    · simp only [elabExpr, h, Bool.false_eq_true, ↓reduceIte, Elaborated.op, Elaborated.opAt, withDropsOf] <;>
        (repeat' split) <;> rfl
    · simp only [elabExpr, h, ↓reduceIte]
  | _ => simp only [elabExpr, Elaborated.op, Elaborated.opAt, withDropsOf] <;> (repeat' split) <;> rfl

end MojoGrimoire.Elab
