import MojoGrimoire.Check.Stmt

/-!
Equations of the checking of a statement that holds no block, by its form:
a declaration of a variable other than `_`, which checks its type and
initializer and introduces its slot, and an expression statement.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A declaration of a variable other than the discard pattern `_` is
checked as a declaration (`checkDecl`). -/
theorem checkSimple_decl (prog : Program) (sig : FunDecl) (x : Name) (t : Ty)
    (init : Option Expr) (named : x ≠ "_") :
    checkSimple prog sig (.decl x t init) = checkDecl prog x t init := by
  simp [checkSimple, named]

/-- Validating an expression statement types its expression, by reference
when it returns one through a `var` parameter (`deadCall`), and checks
that a returned reference does not point into a temporary, and that a
call's result, a temporary that ends there, may be destroyed. -/
theorem checkSimple_expr (prog : Program) (sig : FunDecl) (e : Expr) :
    checkSimple prog sig (.expr e) = (match e with
      | .place p => (do
        checkIndices prog p
        let _ ← placeTy prog p
        locateReads prog p)
      | .transfer p => (do
        requireOwnOrigin prog p
        checkIndices prog p
        unless ← fieldOfValue prog p do discard (requireTransferable prog p))
      | e => (do
        checkSetter prog e
        let dead := (← deadCall prog e).isSome
        let t ← if dead then locateResult prog e else checkExprAs prog false e
        if (← tempOrigin prog false e) then
          throw (CheckError.notAPlace (calleeOf e))
        if e matches .call .. then requireDeinitable prog t "(expression temporary)")) := by
  cases e <;> rfl

/-- An expression statement that is a place only types and locates it: it
neither copies nor moves the value, and a bare variable or a field of one
need not be initialized. -/
theorem checkSimple_expr_place (prog : Program) (sig : FunDecl) (p : Place) :
    checkSimple prog sig (.expr (.place p)) = (do
      checkIndices prog p
      let _ ← placeTy prog p
      locateReads prog p) := rfl

/-- An expression statement that is `p^` checks a transfer of `p` but does
not move the value out. -/
theorem checkSimple_expr_transfer (prog : Program) (sig : FunDecl) (p : Place) :
    checkSimple prog sig (.expr (.transfer p)) = (do
      requireOwnOrigin prog p
      checkIndices prog p
      unless ← fieldOfValue prog p do discard (requireTransferable prog p)) := rfl

/-- An expression statement that is neither a place nor `p^` has no setter
or returned reference to check. It validates just the expression. -/
theorem checkSimple_plainExpr (prog : Program) (sig : FunDecl) (e : Expr)
    (plain : e matches .int _ | .num _ | .bool _ | .unary .. | .binary ..) :
    checkSimple prog sig (.expr e) = (do
      let _ ← checkExprAs prog false e
      pure ()) := by
  cases e <;> first | rfl | contradiction

end MojoGrimoire.Check
