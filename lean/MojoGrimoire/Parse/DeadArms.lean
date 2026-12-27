import MojoGrimoire.Comptime.Norm
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.TargetNames
import MojoGrimoire.Parse.TextValues
import MojoGrimoire.Parse.VariableUses

/-!
The arm of `a if c else b` that never runs, since `c` is known at compile time (#1753).

Its names and types are looked at all the same. A number made from a text there, such as `Int("1")`,
is `ambiguousCall`, though it is none in an arm that runs or that may run.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Comptime

/-- The callee that marks the argument of a number type in an arm that never runs. -/
def deadArgument : Name := "$dead"

/-- The expression `e` of an arm that never runs, with the argument of each number type in it marked. The
depth of such calls in one another is at most `n`. -/
def deadArm : Nat → Expr → Option (Id Expr)
  | n + 1, .call f [e] =>
    if (NumTy.ofName? f).isNone || (splitKeyword e).1.isSome || e matches .int _ | .num _ | .bool _ | .call "$dead" _ then none else
    some (.call f [.call deadArgument [Expr.visit (m := Id) (deadArm n) e]])
  | _, _ => none

/-- The condition and the arms `args` of a conditional, with what is marked in the arm that never runs
(`deadArm`). -/
def markedArms (args : List Expr) : List Expr :=
  let mark := Expr.visit (m := Id) (deadArm 8)
  match args with
  | [c, a, b] => match (plainNorm c).truth? with
    | some true => [c, a, mark b]
    | some false => [c, mark a, b]
    | none => args
  | args => args

/-- The conditional `e` with what is marked in the arm that never runs, and in those of the conditionals
in it, at most `n` deep. -/
def markedConditional : Nat → Expr → Option (Id Expr)
  | n + 1, .call f args =>
    if f != condCall then none else some (.call f ((markedArms args).map (Expr.visit (m := Id) (markedConditional n))))
  | _, _ => none

/-- The statement `s` with what is marked in the arms of its conditionals that never run. -/
def markedStmt (s : Stmt) : Stmt :=
  if Stmt.names condCall s then Id.run (Stmt.visit (markedConditional 8) s) else s

/-- The marked argument `r` of a number type, once it is inferred: a text is `ambiguousCall`. -/
def deadText (r : Expr × Option Ty) : Expr × Option Ty :=
  if textTy r.2 || viewsText r.2 then (.call (ambiguousName "Int.__init__") [], none) else r

end MojoGrimoire.Parse
