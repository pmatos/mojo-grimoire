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

/-- The statements `break` and `continue`, which are outside the subset
until #276 supports them (#268). The parser reads each as a call of a
callee of its name, for the check of the constructs outside the subset to
report: no function or struct of a program has either name, since both
are keywords. -/
def loopExits : List String := ["break", "continue"]

/-- The keywords, which are not names. -/
def keywords : List String :=
  ["def", "fn", "struct", "var", "ref", "if", "elif", "else", "while", "return", "pass",
   "and", "or", "not", "True", "False", "out", "mut", "deinit", "raises"] ++ loopExits

/-- Reads a name where the compiler also takes every keyword, since it reads
it with `allowKeyword`: a method's name in a struct, and the name of a field
or a method after `.` (#268, #278). -/
def memberName : P Name := do
  match ← next with
  | .ident x => pure x
  | _ => fail "expected a name"

/-- Reads a name, or fails. -/
def name : P Name := do
  let x ← memberName
  if keywords.contains x then fail s!"`{x}` is a keyword" else pure x

/-- Fails on `fn`, which the compiler removed and fails to parse (#434). -/
def fnRemoved {α : Type} : P α := fail "`fn` has been removed; use `def` instead"

/-- Reads the name of a `var` or `ref` declaration, which the compiler reads
as an expression, where `fn` is removed. -/
def declName : P Name := do
  if ← atKw "fn" then fnRemoved else name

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
