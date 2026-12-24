import MojoGrimoire.Parse.Expr

/-!
The place that a `for` assigns each value to, as in `for p.x in xs`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the target of a `for` that binds as `b` says is no name to declare: an
expression to assign to, or a literal, which no loop can assign to. -/
def isStored (b : LoopBinding) : P Bool := do
  if b != .plain then return false
  match ← peek, ← peek2 with
  | some (.ident x), some t => pure ([.sym ".", .sym "[", .sym "("].contains t || ["True", "False", "None"].contains x)
  | some (.int _), _ | some (.float _), _ | some (.str _), _ => pure true
  | _, _ => pure false

/-- Whether the place `p` is a variable or a field of one, which nothing has to find. -/
def isField : Place → Bool
  | .var _ => true
  | .field p _ => isField p
  | _ => false

/-- Reads the place that a `for` assigns each value to, which `chain` reads, as
the assignment that starts its body (#1819). A place that an index or a call finds is
first bound to a reference (`placeName`), since it is found once in each round. -/
def storedTarget (chain : P Term) : P (List Stmt) := do
  let t ← chain
  let value : Expr := .place (.var targetName)
  match t with
  | .place p => if isField p then return [.assign p value]
  | _ => pure ()
  pure [.refDecl placeName t.toExpr, .assign (.var placeName) value]

end MojoGrimoire.Parse
