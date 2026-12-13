import MojoGrimoire.Parse.Monad

/-!
The names, keywords and types of the concrete syntax.

Every recursive function of the parser takes fuel, which each call spends, so parsing is
total; a run that spends it all reports a program too deeply nested to
parse. Fuel of a few times the number of tokens is always enough, since
each call either reads a token or descends a fixed number of levels.

A type left for inference is written `unknown`, which is no Mojo type, so
the placeholder cannot be confused with a type the program declares, such
as `None` (#131). Inference replaces it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The keywords of the statements `break` and `continue`, which the parser
reads as the statement `loopExit` (#276). -/
def loopExits : List String := Core.Name.loopExits

/-- The words that Mojo reserves beyond `Core.Name.keywords`: those of
other statements and expressions, and those it keeps for later. None of
them can name a variable, a parameter, a field, a function or a struct,
or stand where a type or a name is read (#929). `alias` is not among
them. -/
def reservedWords : List String :=
  ["as", "assert", "async", "await", "case", "class", "comptime", "del", "except",
   "finally", "for", "from", "global", "import", "in", "is", "lambda", "match", "nonlocal",
   "raise", "trait", "try", "with", "yield", "__enum", "__extension", "__match",
   "__mlir_region"]

/-- The keywords, which are not names. -/
def keywords : List String := Core.Name.keywords ++ reservedWords

/-- The keywords that start an expression or a pattern of their own,
outside the subset, where a name or a type is read: a syntax error at the
token after the keyword, which may stand on a later line, inside
brackets. -/
def expressionKeywords : List String := ["async", "await", "comptime", "not", "ref", "var"]

/-- The names of the prelude's values that no declaration may bind,
though an expression may use them, and `None` is also a type (#921). -/
def unbindableNames : List String := ["None", "__is_run_in_comptime_interpreter"]

/-- Reads a name where the compiler also takes every keyword, since it reads
it with `allowKeyword`: a method's name in a struct, and the name of a field
or a method after `.` (#268, #278). -/
def memberName : P Name := do
  let some (.ident x) ← peek | fail "expected a name"
  let _ ← next
  pure x

/-- Reads a name, or fails at a keyword: at the token after it for one
that starts an expression, and at its own line otherwise. -/
def name : P Name := do
  if let some (.ident x) ← peek then
    if expressionKeywords.contains x then
      let _ ← next
      fail s!"`{x}` is a keyword"
    if keywords.contains x then fail s!"`{x}` is a keyword"
  memberName

/-- Reads the name that a declaration binds: of a variable, a parameter,
a field, a function or a struct, or fails at the line of a keyword. -/
def bindingName : P Name := do
  if let some (.ident x) ← peek then
    if unbindableNames.contains x then fail s!"`{x}` cannot be the name of a declaration"
    if keywords.contains x then fail s!"`{x}` is a keyword"
  memberName

/-- Fails on `fn`, which the compiler removed and fails to parse (#434). -/
def fnRemoved {α : Type} : P α := fail "`fn` has been removed; use `def` instead"

/-- Reads the name of a `var` or `ref` declaration, which the compiler reads
as an expression, where `fn` is removed. -/
def declName : P Name := do
  if ← atKw "fn" then fnRemoved else bindingName

/-- Reads a name where a declaration cannot use the discard pattern.
Local declarations may discard, and methods take any member name. -/
def nonDiscardName : P Name := do
  if ← atKw "_" then fail "expected a name"
  bindingName

/-- A type argument of `List` or `Array` as the parser reads it: `None`
there is a value where Mojo expects a type, which the compiler rejects. It
is read as `unknown`, which the checker rejects as `invalidType`, as it
did before `None` was a type a variable may have (#183). -/
def typeArgument : Ty → Ty
  | .noneType => .unknown
  | t => t

/-- Reads a type: `Int`, `Bool`, `None`, `List[T]`, `Array[T, N]` with
`N` a literal, or the name of a struct. -/
def ty : Nat → P Ty
  | 0 => fail "a type too deeply nested"
  | fuel + 1 => do
    match ← name with
    | "Int" => pure .int
    | "Bool" => pure .bool
    | "None" => pure .noneType
    | "List" => do
      expectSym "["
      let t ← ty fuel
      expectSym "]"
      pure (.list (typeArgument t))
    | "Array" => do
      expectSym "["
      let t ← ty fuel
      expectSym ","
      let .int n ← next | fail "expected the size of an array"
      expectSym "]"
      pure (.array (typeArgument t) n)
    | s => pure (.struct s)

end MojoGrimoire.Parse
