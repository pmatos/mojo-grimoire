import MojoGrimoireProofs.Soundness.StructFunctions

/-!
The initializer grammar of the first widening of `StructFunctions`.
It uses the original public rules for parameter types and field paths.
A recursive return inspects the argument list against the same signature,
without descending into the initializer a second time.
-/

namespace MojoGrimoire.Soundness.StructFunctions.v1
open MojoGrimoire.Core MojoGrimoire.Check

theorem borrow_eq (prog : Program) (P : List (Name × Ty)) (e : Expr) :
    borrow prog P e = forwardPlace prog P e := by
  cases e <;> simp only [borrow, forwardPlace, fieldRoot_eq, fieldPathTy_eq] <;> rfl

theorem forwarded_eq (prog : Program) (name : Name) (ps : List Param) (a : Expr) :
    forwarded prog name ps a = initializerBorrow prog name ps a := by
  cases a <;> simp only [forwarded, initializerBorrow, borrow_eq, fieldRoot_eq] <;> rfl

theorem forwarding_eq (prog : Program) (name : Name) (ps : List Param) (args : List Expr)
    (params : List Param) :
    forwarding prog name ps args params = initializerForward prog name ps args params := by
  induction args generalizing params with
  | nil => rfl
  | cons a rest ih =>
    simp only [forwarding, initializerForward, forwarded_eq, ih]
    rfl

mutual
theorem scalar_eq (prog : Program) (name : Name) (ps : List Param) : (e : Expr) →
    scalar prog name ps e = initializerExpr prog name ps e
  | .place (.field ..) => readsField_eq _ _ _
  | .call f args => by
    simp only [scalar, initializerExpr, forwarding_eq, actuals_eq prog name ps args]
    rfl
  | .unary _ a => scalar_eq prog name ps a
  | .binary _ a b => by simp only [scalar, initializerExpr, scalar_eq prog name ps a, scalar_eq prog name ps b]
  | .place (.var _) | .place (.index ..) | .place (.transferred _) | .int _ | .bool _ | .str _
  | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. => rfl

theorem actuals_eq (prog : Program) (name : Name) (ps : List Param) : (args : List Expr) →
    actuals prog name ps args = initializerArgs prog name ps args
  | [] => rfl
  | a :: rest => by
    simp only [actuals, initializerArgs, scalar_eq prog name ps a, forwarded_eq, actuals_eq prog name ps rest]
end

theorem target_eq (prog : Program) (name : Name) (p : Place) :
    target prog name p = initializerField prog name p := by
  cases p <;> simp only [target, initializerField, fieldRoot_eq, fieldPathTy_eq]

theorem source_eq (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (t : Ty) (e : Expr) :
    source prog name ps fresh t e = initializerSource prog name ps fresh t e := by
  cases e <;> simp only [source, initializerSource, scalar_eq, target_eq] <;> rfl

/-- Each return in the public grammar is bare or constructs a replacement. -/
theorem body_ops (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (stmts : List Stmt)
    (h : body prog name ps fresh stmts = true) :
    initializerBlock prog name ps fresh stmts = true := by
  have names : ordinaryNames prog ps = initializerParams prog ps := rfl
  have args : mutableArgs = initializerActuals := rfl
  induction fresh, stmts using body.induct <;>
    simp only [body, names, args, source_eq, target_eq, forwarding_eq, actuals_eq, Bool.and_eq_true] at h <;>
    try contradiction
  all_goals simp only [initializerBlock, Bool.and_eq_true]
  all_goals grind

theorem eligible_ops {prog : Program} {sd : StructDecl} {fd : FunDecl}
    (h : eligible prog sd fd = true) : initializerEligible prog sd fd = true := by
  simp only [eligible, initializerEligible, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, body_ops _ _ _ _ _ h.2⟩

end MojoGrimoire.Soundness.StructFunctions.v1
