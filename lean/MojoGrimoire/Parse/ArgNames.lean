import MojoGrimoire.Parse.Parser

/-!
The name that an argument of a call may start with, `x=e` (#1740). A name
that a call gives twice, and a positional argument after a named one, are
syntax errors.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What `*` before an argument is read as. -/
def valuesMark : Name := "*"

/-- Reads `x=` where the name of a parameter starts an argument, after
those that name the parameters `seen`, or the `*` or `**` before one. Between brackets, where the call is
`mixed`, a positional argument may follow a keyword, and no `*` stands. No call takes two of the name `mlir_value`, which
the reading of the call tells (#2505). After `**e`, which is among the `seen` as
`keywordsMark`, none may. -/
def argName (seen : List Name) (mixed := false) : P (Option Name) := do
  match ← peek, ← peek2 with
  | some (.ident x), some (.sym "=") =>
    if keywords.contains x || appliedNames.contains x then return none
    if seen.contains x && x != "mlir_value" then fail s!"keyword argument '{x}' was already used"
    let _ ← next
    let _ ← next
    pure (some x)
  | _, _ =>
    if seen.contains keywordsMark && !(← atSym keywordsMark) then
      fail "positional argument must not follow keyword unpacking"
    unless mixed || seen.isEmpty || (← atSym keywordsMark) do
      fail "positional argument must not follow a keyword argument"
    if !mixed then if ← acceptSym valuesMark then return some valuesMark
    if ← acceptSym keywordsMark then return some keywordsMark
    pure none

/-- The argument `e` after `x=`, `*` or `**`, or after none of them (`argName`). `*e`
gives each value of a parameter `*xs` (`unpackCall`), and `**e` those of a parameter
`**k` as its value (#1917). -/
def argument (x? : Option Name) (e : Expr) : Expr :=
  match x? with
  | none => e
  | some x => if x == valuesMark then .call unpackCall [e] else keywordArg x e

/-- Whether an index given by keyword, `x=e` or `**e`, is next. -/
def atIndexName : P Bool := do
  if ← atSym keywordsMark then return true
  pure ((← peek) matches some (.ident _) && (← peek2) == some (.sym "="))

/-- Reads the end and the step of a slice after its first `:`, where `part ends` reads a part up to
one of the symbols `ends`, or none if it is left out. -/
def sliceRest (part : List String → P (Option Expr)) : P (Option Expr × Option Expr) := do
  let stop ← part [":", "]", ","]
  return (stop, ← if ← acceptSym ":" then part ["]", ","] else pure none)

end MojoGrimoire.Parse
