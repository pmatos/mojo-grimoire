import MojoGrimoire.Check.Change

/-!
The drops in a statement's operands, before instantiation removes the
hidden names (#305). Each walk takes the places that die later as a
suffix. Only the drops at the current operation need to be prepended,
even when its first argument contains all the earlier drops.
-/

namespace MojoGrimoire.Check.DropOrder

open MojoGrimoire.Core

mutual
def place : Place → List Place → List Place
  | .var _, tail => tail
  | .field p _, tail | .transferred p, tail => place p tail
  | .index p i, tail => place p (expr i tail)
  | .deref _ e, tail => expr e tail

def expr : Expr → List Place → List Place
  | .place p, tail | .transfer p, tail | .copy p, tail => place p tail
  | .call _ es, tail | .list _ es, tail | .listInit _ es, tail => args es tail
  | .method p _ es, tail => place p (args es tail)
  | .unary _ a, tail | .temp _ a, tail => expr a tail
  | .binary _ a b, tail => expr a (expr b tail)
  | .withDrops e pre early post, tail => expr e (pre ++ (early ++ (post ++ tail)))
  | .callValue _ c es, tail => expr c (args es tail)
  | .int _, tail | .num _, tail | .bool _, tail | .str _, tail | .funRef _, tail => tail

def args : List Expr → List Place → List Place
  | [], tail => tail
  | e :: es, tail => expr e (args es tail)
end

mutual
theorem place_eq (p : Place) (tail : List Place) : place p tail = placeDrops p ++ tail := by
  cases p <;> simp only [place, placeDrops, place_eq, expr_eq, List.nil_append, List.append_assoc]
termination_by structural p

theorem expr_eq (e : Expr) (tail : List Place) : expr e tail = exprDrops e ++ tail := by
  cases e <;> simp only [expr, exprDrops, place_eq, expr_eq, args_eq, List.nil_append, List.append_assoc]
termination_by structural e

theorem args_eq (es : List Expr) (tail : List Place) : args es tail = exprsDrops es ++ tail := by
  cases es <;> simp only [args, exprsDrops, expr_eq, args_eq, List.nil_append, List.append_assoc]
termination_by structural es
end

def fromPlace (p : Place) := place p []
def fromExpr (e : Expr) := expr e []
def fromArgs (es : List Expr) := args es []

@[csimp] theorem placeDrops_eq_fromPlace : placeDrops = fromPlace := by
  funext p
  simp only [fromPlace, place_eq, List.append_nil]

@[csimp] theorem exprDrops_eq_fromExpr : exprDrops = fromExpr := by
  funext e
  simp only [fromExpr, expr_eq, List.append_nil]

@[csimp] theorem exprsDrops_eq_fromArgs : exprsDrops = fromArgs := by
  funext es
  simp only [fromArgs, args_eq, List.append_nil]

end MojoGrimoire.Check.DropOrder
