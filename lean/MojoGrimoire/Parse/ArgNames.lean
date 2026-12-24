import MojoGrimoire.Parse.Parser

/-!
The name that an argument of a call may start with, `x=e` (#1740). A name
that a call gives twice, and a positional argument after a named one, are
syntax errors.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads `x=` where the name of a parameter starts an argument, after
those that name the parameters `seen`. Between brackets, where the call is
`mixed`, a positional argument may follow a keyword. -/
def argName (seen : List Name) (mixed := false) : P (Option Name) := do
  match ← peek, ← peek2 with
  | some (.ident x), some (.sym "=") =>
    if keywords.contains x || appliedNames.contains x then return none
    if seen.contains x then fail s!"keyword argument '{x}' was already used"
    let _ ← next
    let _ ← next
    pure (some x)
  | _, _ =>
    unless mixed || seen.isEmpty do fail "positional argument must not follow a keyword argument"
    pure none

/-- Whether an index given by keyword, `x=e`, is next. -/
def atIndexName : P Bool := do
  pure ((← peek) matches some (.ident _) && (← peek2) == some (.sym "="))

end MojoGrimoire.Parse
