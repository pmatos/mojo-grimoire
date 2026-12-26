import MojoGrimoire.Comptime.ErrorMarks
import MojoGrimoire.Comptime.Expression

/-!
A constant where a value of another type is expected (#1918).

A constant that is a list makes no value where it is used (`madeImplicitly`),
which is an error, but where a struct of the program is expected, its type is
wrong first.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What stands for the statement whose place in a function is asked for. -/
def hereCall : Expr := .call "$here" []

/-- Whether an error raised in the scope `sc` leaves the function around it. -/
def leavesFunction (sc : Scope) : Bool :=
  (Stmt.blockCallsLeft (sc.wrap [.expr hereCall])).contains hereCall

/-- The type and the constant that the statement `s` gives it: those of a
declaration, or the type of the errors of the function and what is raised. -/
def expectedConstant? (sc : Scope) : Stmt → Option (Ty × Place)
  | .decl _ t (some (.place p)) => some (t, p)
  | .expr (.call f [.place p]) =>
    if f == raiseCallee && leavesFunction sc then some (sc.within.error, p) else none
  | _ => none

/-- Rejects the statement `s` where it gives a constant that makes no value to a
struct of the program that nothing converts to. -/
def refuseMisfit (r : Reader) (sc : Scope) (s : Stmt) : M Unit := do
  let some (.struct x, p) := expectedConstant? sc s | return
  let some sd := (← get).source.structs.find? (·.name == x) | return
  if !sd.implicitInits.isEmpty then return
  if let some (.value _ u) ← r.known sc p then
    if !madeImplicitly (← get).out u then reject sc (.typeMismatch (.struct x) u)

end MojoGrimoire.Comptime
