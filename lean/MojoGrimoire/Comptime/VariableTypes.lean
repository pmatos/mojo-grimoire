import MojoGrimoire.Comptime.TypeOf
import MojoGrimoire.Parse.TypeExpression

/-!
A variable in an expression that stands where a type does (#1596).

The value of a variable is known only when the program runs, so an expression with one
is no type, but for a member that the type of the variable gives, `x.E`. It is
checked as it would be anywhere else, and an error of its own comes first
(`tests/sweep/type-places/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The expression whose text in parentheses is `x`. -/
def writtenExpression? (x : Name) : Option Expr := do
  let toks ← (lex x).toOption
  let (e, _) ← ((expr (10 * toks.length + 100)).run (textState x toks)).toOption
  pure e

/-- The variable of the scope `sc` that the expression `e` names, if it names one. -/
def variableIn? (sc : Scope) (e : Expr) : Option Name :=
  (sc.names.find? fun (x, m) => m.isVariable && Expr.names x e).map (·.1)

/-- Whether what the expression `e` is in the scope `sc` depends on a variable. -/
def needsVariable (r : Reader) (sc : Scope) (e : Expr) : M Bool := do
  if (variableIn? sc e).isNone then return false
  let .place p := e | return true
  pure ((← r.known sc p).all fun m => m matches .dynamic | .held _ | .pack ..)

/-- The part of the place `p` that is computed first and gives a value which only
the running program knows: what follows, `.k`, is not looked at. A member of a
variable itself is. -/
def firstComputed : Place → Place
  | .field (.field p j) _ => firstComputed (.field p j)
  | .field (.var x) k => .field (.var x) k
  | .field p _ => p
  | p => p

/-- Rejects the expression `e`, which stands where a type does and is none: with its own
error, or else as a value. -/
def rejectVariable {α : Type} (r : Reader) (sc : Scope) (e : Expr) : M α := do
  let e := if let .place p := e then .place (firstComputed p) else e
  if let some x := variableIn? sc e then
    let _ ← typeOfValue? r sc e
    reject sc (dynamicError x)
  let read ← r.expr { sc with static := true } e
  if let some (.call m _) := markIn? [read] then
    if let some why := (← get).marks.lookup m then reject sc why
  reject sc ((← r.wrong sc read).getD (.valueAsType (Print.exprText 0 e)))

/-- Rejects the type named `s`, a member or a subscript of a variable or a subscript of
a constant, unless it is a type that the type of the variable gives. -/
def checkVariables (r : Reader) (sc : Scope) (s : Name) : M Unit := do
  unless !isTypeExpression s && s.any (fun c => c == '.' || c == '[') do return
  let some e := writtenExpression? s!"({s})" | return
  if ← needsVariable r sc e then rejectVariable r sc e
  if !s.endsWith "]" then return
  if let some (h, _) := nameParts s then
    if (← r.known sc (.var h)).any (·.subscripts) then rejectVariable r sc e

end MojoGrimoire.Comptime
