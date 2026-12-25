import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.Chain
import MojoGrimoire.Parse.Dispatch

/-!
Expressions with a name that nothing declares (#1600).

Such an expression has no type, and its error is that name. A loop over one is
not a loop over something that has no rule here.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether nothing that `prog` or the prelude declares or that the program
imports has the name `x`, and no variable in scope has it. A name with a mark in it is the
model's own. -/
def TyEnv.undeclared (env : TyEnv) (prog : Program) (x : Name) : Bool :=
  x == noOperator || (env.lookup x).isNone && !x.any (fun c => c == '$' || c == '.' || c == '[') &&
    !prog.imported.contains x && Check.nameKind prog x == .unknown

mutual
/-- Whether the place `p` has a name that nothing declares. -/
def Place.hasUndeclared (prog : Program) (env : TyEnv) : Place → Bool
  | .var x => env.undeclared prog x
  | .field p _ | .transferred p => Place.hasUndeclared prog env p
  | .index p i => Place.hasUndeclared prog env p || Expr.hasUndeclared prog env i
  | .deref _ e => Expr.hasUndeclared prog env e

/-- Whether the expression `e` has a name that nothing declares. The iterable of a loop
with one is no construct outside the subset: its error is found when the loop is checked. -/
def Expr.hasUndeclared (prog : Program) (env : TyEnv) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => Place.hasUndeclared prog env p
  | .call f es => env.undeclared prog f || Expr.listUndeclared prog env es
  | .list _ es | .listInit _ es => Expr.listUndeclared prog env es
  | .method p _ es => Place.hasUndeclared prog env p || Expr.listUndeclared prog env es
  | .callValue _ c es => Expr.hasUndeclared prog env c || Expr.listUndeclared prog env es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.hasUndeclared prog env a
  | .binary _ a b => Expr.hasUndeclared prog env a || Expr.hasUndeclared prog env b

/-- Whether one of the expressions `es` has a name that nothing declares. -/
def Expr.listUndeclared (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => false
  | e :: es => Expr.hasUndeclared prog env e || Expr.listUndeclared prog env es
end

end MojoGrimoire.Parse
