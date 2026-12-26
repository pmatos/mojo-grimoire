import MojoGrimoire.Core.Comprehension

/-!
Which variables a statement names, and which of them it reads each time that it
runs (#1332).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- Whether the place `p` names the variable `x`. -/
def Place.names (x : Name) : Place → Bool
  | .var y => y == x
  | .field p _ | .transferred p => Place.names x p
  | .index p i => Place.names x p || Expr.names x i
  | .deref _ e => Expr.names x e

/-- Whether the expression `e` names the variable `x`, as a callee too. -/
def Expr.names (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => Place.names x p
  | .call f es => f == x || Expr.listNames x es
  | .list _ es | .listInit _ es => Expr.listNames x es
  | .method p _ es => Place.names x p || Expr.listNames x es
  | .callValue _ c es => Expr.names x c || Expr.listNames x es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.names x a
  | .binary _ a b => Expr.names x a || Expr.names x b

/-- Whether one of the expressions `es` names the variable `x`. -/
def Expr.listNames (x : Name) : List Expr → Bool
  | [] => false
  | e :: es => Expr.names x e || Expr.listNames x es
end

mutual
/-- Whether the statement `s` names the variable `x`, declares it again
included. -/
def Stmt.names (x : Name) : Stmt → Bool
  | .decl y _ e => y == x || e.any (Expr.names x)
  | .refDecl y e => y == x || Expr.names x e
  | .assign p e => Place.names x p || Expr.names x e
  | .expr e | .discard e => Expr.names x e
  | .print es => Expr.listNames x es
  | .ifElse c a b => Expr.names x c || Stmt.blockNames x a || Stmt.blockNames x b
  | .whileLoop c body => Expr.names x c || Stmt.blockNames x body
  | .ret e => e.any (Expr.names x)
  | .drop p | .dropIfPresent p => Place.names x p
  | .pass | .loopExit _ => false

/-- Whether a statement of the block `ss` names the variable `x`. -/
def Stmt.blockNames (x : Name) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.names x s || Stmt.blockNames x ss
end

mutual
/-- Whether evaluating the place `p` always reads the variable `x`. -/
def Place.reads (x : Name) : Place → Bool
  | .var y => x == y
  | .field p _ | .transferred p => Place.reads x p
  | .index p i => Place.reads x p || Expr.reads x i
  | .deref _ e => Expr.reads x e

/-- Whether evaluating the expression `e` always reads the variable `x`: not
only in an arm of a conditional that does not choose between two places, in the
right operand of `and` or `or`, or in a clause of a comprehension after the first. -/
def Expr.reads (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => Place.reads x p
  | .call "$if" [c, .place p, .place q] => Expr.reads x c || Place.reads x p || Place.reads x q
  | .call "$if" [c, _, _] | .call "$when" [c, _] => Expr.reads x c
  | .call f [t, a, e] =>
    if (loopBinding? f).isSome then Expr.reads x a else f == x || Expr.listReads x [t, a, e]
  | .call f es => f == x || Expr.listReads x es
  | .list _ es | .listInit _ es => Expr.listReads x es
  | .method p _ es => Place.reads x p || Expr.listReads x es
  | .callValue _ c es => Expr.reads x c || Expr.listReads x es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.reads x a
  | .binary op a b => Expr.reads x a || op != .and && op != .or && Expr.reads x b

/-- Whether evaluating the expressions `es` always reads the variable `x`. -/
def Expr.listReads (x : Name) : List Expr → Bool
  | [] => false
  | e :: es => Expr.reads x e || Expr.listReads x es
end

/-- Whether the statement `s` reads the variable `x` itself, and not only in a
block that it holds or in the condition of a `while`. -/
def Stmt.reads (x : Name) : Stmt → Bool
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) | .ifElse e .. => Expr.reads x e
  | .assign p e => Place.reads x p || Expr.reads x e
  | .print es => Expr.listReads x es
  | .whileLoop (.call f [e]) _ => (loopBinding? f).isSome && Expr.reads x e
  | _ => false

end MojoGrimoire.Parse
