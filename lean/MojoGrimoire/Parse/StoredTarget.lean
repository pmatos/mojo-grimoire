import MojoGrimoire.Parse.Expr
import MojoGrimoire.Parse.Patterns

/-!
A `for` that assigns each value to what an expression names, as in `for f(i) in xs`.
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

/-- Reads the place that a `for` assigns each value to, which `chain` reads, as the
statements that start its body (`storeTarget`, #1819), or nothing, reading nothing,
when it is the first of several targets or of an operator. -/
def storedTarget (chain : P Term) : P (List Stmt) := do
  let start ← get
  let t ← chain
  if !(← atKw "in") then
    set start
    return []
  pure (storeTarget t.toExpr)

end MojoGrimoire.Parse
