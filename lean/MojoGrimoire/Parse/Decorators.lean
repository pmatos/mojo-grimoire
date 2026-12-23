import MojoGrimoire.Parse.Parser

/-!
Reading decorators (#1819).

A decorator stands on a line of its own before a declaration, `@name` or
`@name(…)`. Its arguments are the forms of `MojoGrimoire.Core.DecoratorArg`.
`@fieldwise_init`, `@staticmethod` and `@implicit` are recorded with the
struct; which of the others a declaration may have is not decided here
(`MojoGrimoire.Check.checkDecorators`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads one argument of a decorator. -/
def decoratorArg : P DecoratorArg := do
  if ← acceptSym "." then return .level (← memberName)
  if ← acceptSym "-" then
    let .int n ← next | fail "an argument of a decorator that is no literal"
    return .number (-n)
  match ← next with
  | .str s => pure (.text s)
  | .int n => pure (.number n)
  | .ident "InlineLevel" => do expectSym "."; pure (.level (← memberName))
  | .ident k => do
    expectSym "="
    match ← next with
    | .str s => pure (.keyText k s)
    | .ident "True" => pure (.keyBool k true)
    | .ident "False" => pure (.keyBool k false)
    | .ident x => pure (.keyName k x)
    | _ => fail "an argument of a decorator that is no literal"
  | _ => fail "an argument of a decorator that is no literal"

/-- Reads the arguments of a decorator, after its `(` and up to its `)`. A
comma may follow the last. -/
def decoratorArgs : Nat → P (List DecoratorArg)
  | 0 => fail "too many arguments of a decorator"
  | n + 1 => do
    if ← acceptSym ")" then return []
    let a ← decoratorArg
    if ← acceptSym "," then return a :: (← decoratorArgs n)
    expectSym ")"
    return [a]

/-- The decorators that change more than how a declaration is compiled: which
values must be destroyed by a call, and which functions may be used. They are
outside the model. -/
def outsideDecorators : List Name := ["explicit_destroy", "unavailable", "stable"]

/-- Reads the decorators before a declaration, each on a line of its own. The
form of `@always_inline("builtin")`, which also limits the body to some
operations that the compiler evaluates itself, is outside the model, as are
`outsideDecorators`. -/
def decorators : Nat → P (List Decorator)
  | 0 => fail "too many decorators"
  | n + 1 => do
    unless ← acceptSym "@" do return []
    let d : Decorator := { name := ← name, args := ← (do if ← acceptSym "(" then some <$> decoratorArgs n else pure none) }
    if d == { name := "always_inline", args := some [.text "builtin"] } then fail "`@always_inline(\"builtin\")`"
    if outsideDecorators.contains d.name then fail s!"`@{d.name}`"
    unless (← peek) == some .newline do fail "a decorator must be on a line of its own"
    let _ ← next
    return d :: (← decorators n)

/-- The first of the decorators `ds` that `keep` takes, and the others. -/
def takeDecorator (keep : Decorator → Bool) (ds : List Decorator) : Option Decorator × List Decorator :=
  match ds.findIdx? keep with
  | some i => (ds[i]?, ds.eraseIdx i)
  | none => (none, ds)

/-- What the decorators of a method say: that it takes no receiver
(`@staticmethod`), that it is a conversion (`@implicit`), and the others,
with the line of the first. -/
structure MethodDecorators where
  static : Bool := false
  implicit : Bool := false
  others : List Decorator := []
  line : Nat := 0

/-- Reads the decorators of a method, or of a constant or a field when no
`def` follows. `@implicit` may have empty parentheses, or say that the
conversion is deprecated. A second `@staticmethod` or `@implicit` says
nothing new. A `@staticmethod` with arguments is kept too, for its error. -/
def methodDecorators (fuel : Nat) : P MethodDecorators := do
  let line ← curLine
  let ds ← decorators fuel
  let converts (d : Decorator) := d.name == "implicit" &&
    [none, some [], some [.keyBool "deprecated" true], some [.keyBool "deprecated" false]].contains d.args
  if ← atKw "fn" then fnRemoved
  pure { static := ds.any (·.name == "staticmethod"), implicit := ds.any converts
         others := ds.filter fun d => d != { name := "staticmethod" } && !converts d
         line }

/-- Fails unless the decorators `ds`, just read from the line `line`, are
right before the constant or the field that follows: `@doc_hidden`, and
`@deprecated` with its reason before a constant. They say nothing that the program keeps. -/
def valueDecorators (ds : List Decorator) (line : Nat) : P Unit := do
  let constant ← atKw "comptime"
  unless constant || (← atKw "var") do fail "expected a declaration after a decorator"
  for d in ds do
    let right := match d.name, d.args with
      | "doc_hidden", none | "doc_hidden", some [] => true
      | "deprecated", some [.text _] => constant
      | _, _ => false
    unless right do throw ⟨line, s!"`@{d.name}` before a constant or a field"⟩

end MojoGrimoire.Parse
