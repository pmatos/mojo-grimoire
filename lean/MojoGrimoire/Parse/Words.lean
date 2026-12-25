import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Brackets

/-!
The names and the keywords of the concrete syntax: which words a declaration
may bind, and which may stand after a `.`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The keywords of the statements `break` and `continue`, which the parser
reads as the statement `loopExit` (#276). -/
def loopExits : List String := Core.Name.loopExits

/-- The keywords that start an expression or a pattern of their own,
outside the subset, where a name or a type is read: a syntax error at the
token after the keyword, which may stand on a later line, inside
brackets. -/
def expressionKeywords : List String := ["async", "await", "comptime", "not", "ref", "var"]

/-- The names of the prelude's values that no declaration may bind,
though an expression may use them, and `None` is also a type (#921). -/
def unbindableNames : List String := ["None", "__is_run_in_comptime_interpreter"]

/-- The names that stand only before a `(`, which no declaration may bind. -/
def appliedNames : List String := ["type_of", "origin_of", "conforms_to"]

/-- Reads a word as it stands, a keyword too. -/
def word : P Name := do
  let some (.ident x) ← peek | failMissing "expected a name"
  let _ ← next
  pure x

/-- Reads a name where the compiler also takes every keyword, since it reads
it with `allowKeyword`: a method's name in a struct, and the name of a field
or a method after `.` (#268, #278). A reserved word there is the name that
backticks give elsewhere (`quotedName`). -/
def memberName : P Name := do
  let x ← word
  pure (if reservedNames.contains x then quotedName x else x)

/-- Reads a name, or fails at a keyword: at the token after it for one
that starts an expression, and at its own line otherwise. -/
def name : P Name := do
  if let some (.ident x) ← peek then
    if expressionKeywords.contains x then
      let _ ← next
      fail s!"`{x}` is a keyword"
    if keywords.contains x then fail s!"`{x}` is a keyword"
    if appliedNames.contains x && (← peek2) != some (.sym "(") then
      let _ ← next
      fail "expected '('"
  else fail "expected a name"
  word

/-- Reads the name that a declaration binds: of a variable, a parameter,
a field, a function or a struct, or fails at the line of a keyword. -/
def bindingName : P Name := do
  if let some (.ident x) ← peek then
    if unbindableNames.contains x || appliedNames.contains x then failMissing s!"`{x}` cannot be the name of a declaration"
    if keywords.contains x then failMissing s!"`{x}` is a keyword"
  word

/-- Fails on `fn`, which the compiler removed and fails to parse (#434). -/
def fnRemoved {α : Type} : P α := fail "`fn` has been removed; use `def` instead"

/-- Reads the name of a `var` or `ref` declaration, which the compiler reads
as an expression, where `fn` is removed. -/
def declName : P Name := do
  if ← atKw "fn" then fnRemoved else bindingName

/-- Reads a name where a declaration cannot use the discard pattern, nor the name
`Self`. Local declarations may discard, and methods take any member name. -/
def nonDiscardName : P Name := do
  if (← atKw "_") || (← atKw "Self") then fail "expected a name"
  bindingName

end MojoGrimoire.Parse
