import MojoGrimoire.Core.Syntax

/-!
The names of the values that views show (#1225).

A view of what a call gives, or of a literal, shows a value with no
variable, which inference holds in a hidden one (`Place.deref`). What such a
place may refer to is known by its name, so no two in a function share one:
once inference has made them all, those of a function are numbered in source
order.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The name `x` of a hidden variable that inference made, numbered: one
that the parser made has a number already. -/
def viewName (x : Name) : StateM Nat Name := do
  if !x.startsWith "$ref" || ((x.drop 4).toString.toList.head?.any Char.isDigit) then return x
  let k ← get
  set (k + 1)
  pure ("$refView" ++ toString k)

mutual
/-- The place `p` with the hidden variables in it numbered (`viewName`). -/
def Place.numberViews : Place → StateM Nat Place
  | .var x => pure (.var x)
  | .field p f => return .field (← Place.numberViews p) f
  | .index p i => return .index (← Place.numberViews p) (← Expr.numberViews i)
  | .transferred p => return .transferred (← Place.numberViews p)
  | .deref x e => return .deref (← viewName x) (← Expr.numberViews e)

/-- The expression `e` with the hidden variables in it numbered
(`viewName`). -/
def Expr.numberViews : Expr → StateM Nat Expr
  | .place p => return .place (← Place.numberViews p)
  | .transfer p => return .transfer (← Place.numberViews p)
  | .copy p => return .copy (← Place.numberViews p)
  | .call f args => return .call f (← Expr.listNumberViews args)
  | .method p m args => return .method (← Place.numberViews p) m (← Expr.listNumberViews args)
  | .unary op a => return .unary op (← Expr.numberViews a)
  | .binary op a b => return .binary op (← Expr.numberViews a) (← Expr.numberViews b)
  | .list t es => return .list t (← Expr.listNumberViews es)
  | .listInit t es => return .listInit t (← Expr.listNumberViews es)
  | .callValue t c args => return .callValue t (← Expr.numberViews c) (← Expr.listNumberViews args)
  | .withDrops e pre early post => return .withDrops (← Expr.numberViews e) pre early post
  | .temp x e => return .temp x (← Expr.numberViews e)
  | e => pure e

/-- The expressions `es`, each numbered (`Expr.numberViews`). -/
def Expr.listNumberViews : List Expr → StateM Nat (List Expr)
  | [] => pure []
  | e :: es => return (← Expr.numberViews e) :: (← Expr.listNumberViews es)
end

mutual
/-- The statement `s` with the hidden variables in it numbered
(`viewName`). -/
def Stmt.numberViews : Stmt → StateM Nat Stmt
  | .decl x t none => pure (.decl x t none)
  | .decl x t (some e) => return .decl x t (some (← Expr.numberViews e))
  | .refDecl x e => return .refDecl x (← Expr.numberViews e)
  | .assign p e => return .assign (← Place.numberViews p) (← Expr.numberViews e)
  | .expr e => return .expr (← Expr.numberViews e)
  | .discard e => return .discard (← Expr.numberViews e)
  | .print es => return .print (← Expr.listNumberViews es)
  | .ifElse c a b =>
    return .ifElse (← Expr.numberViews c) (← Stmt.listNumberViews a) (← Stmt.listNumberViews b)
  | .whileLoop c b => return .whileLoop (← Expr.numberViews c) (← Stmt.listNumberViews b)
  | .ret (some e) => return .ret (some (← Expr.numberViews e))
  | s => pure s

/-- The statements `b`, each numbered (`Stmt.numberViews`). -/
def Stmt.listNumberViews : List Stmt → StateM Nat (List Stmt)
  | [] => pure []
  | s :: b => return (← Stmt.numberViews s) :: (← Stmt.listNumberViews b)
end

/-- The body `b` of a function with the hidden variables in it numbered, from
the first (`viewName`). -/
def numberedViews (b : List Stmt) : List Stmt := ((Stmt.listNumberViews b).run 0).1

end MojoGrimoire.Parse
