import MojoGrimoire.Parse.ConditionalTypes
import MojoGrimoire.Parse.Generics

/-!
What an expression is once the assignments `x := e` in it are done (#1819).

An assignment inside an expression is a statement that runs in its turn, and
its value is then the place that it assigned (`assignCall`). So the type of
an expression that holds one is found with that place in its stead, and a
conditional whose arms assign can still be a reference to one of two places.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The expression `e` with each assignment in it replaced by what it assigns
to. -/
def onceAssigned (e : Expr) : Expr :=
  Expr.mapIn id (fun
    | .call "$assign" [p, _] => p
    | e => e) e

/-- Whether the expression `e` names a variable or a member of one, which
locating again changes nothing. -/
def namesPlainly : Expr → Bool
  | .place p | .transfer p => plain p
  | _ => false
where
  plain : Place → Bool
    | .var _ => true
    | .field p _ => plain p
    | _ => false

/-- The arms `a` and `b` of a conditional once their assignments are done, when
one holds an assignment and the conditional is then a reference to one of the
two places. The value of an assignment that is passed by value names no
storage. -/
def TyEnv.pickedAfter (prog : Program) (env : TyEnv) (a b : Expr) : Option (Expr × Expr) := do
  let (x, y) := (onceAssigned a, onceAssigned b)
  guard (x != a || y != b)
  guard (namesPlainly x && namesPlainly y)
  let (_, t) ← env.picked prog x y
  guard !registerValue prog t
  pure (x, y)

end MojoGrimoire.Parse
