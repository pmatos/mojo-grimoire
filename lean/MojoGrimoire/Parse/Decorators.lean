import MojoGrimoire.Parse.Constants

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

/-- Reads the arguments of `@inline` after its `(`, up to its `)`: each a string, a
level as `decoratorArg` reads one, or an expression whose value is a level. -/
def levelArgs (fuel : Nat) : Nat → P (List DecoratorArg)
  | 0 => fail "too many arguments of a decorator"
  | n + 1 => do
    if ← acceptSym ")" then return []
    let st ← get
    let ends : P Bool := do pure ((← atSym ")") || (← atSym ","))
    let short := (do let a ← decoratorArg; if ← ends then pure a else fail "").run st
    let a ← match short with
      | .ok (.number _, _) | .error _ => do pure (.value (← memberValue (.struct "InlineLevel") (expr fuel) fuel))
      | .ok (a, st) => do set st; pure a
    if ← acceptSym "," then return a :: (← levelArgs fuel n)
    expectSym ")"
    return [a]

/-- The decorators that change more than how a declaration is compiled: which
values must be destroyed by a call, and which functions may be used. They are
outside the model. -/
def outsideDecorators : List Name := ["explicit_destroy", "unavailable", "stable"]

/-- Reads the decorators before a declaration, each on a line of its own, and
gives the line of each. The form of `@always_inline("builtin")`, which also limits the body to some
operations that the compiler evaluates itself, is outside the model, as are
`outsideDecorators`. -/
def decorators : Nat → P (List (Nat × Decorator))
  | 0 => fail "too many decorators"
  | n + 1 => do
    let line ← curLine
    unless ← acceptSym "@" do return []
    let x ← name
    let args ← if ← acceptSym "(" then some <$> (if x == "inline" then levelArgs n n else decoratorArgs n) else pure none
    let d : Decorator := { name := x, args }
    if d == { name := "always_inline", args := some [.text "builtin"] } then fail "`@always_inline(\"builtin\")`"
    if outsideDecorators.contains d.name then fail s!"`@{d.name}`"
    unless (← peek) == some .newline do fail "a decorator must be on a line of its own"
    let _ ← next
    return (line, d) :: (← decorators n)

/-- The first of the decorators `ds` that `keep` takes, and the others. -/
def takeDecorator (keep : Decorator → Bool) (ds : List Decorator) : Option Decorator × List Decorator :=
  match ds.findIdx? keep with
  | some i => (ds[i]?, ds.eraseIdx i)
  | none => (none, ds)

/-- What the decorators of a method say: that it takes no receiver
(`@staticmethod`), that it is a conversion (`@implicit`), and the others;
`all` is every one with its line. -/
structure MethodDecorators where
  static : Bool := false
  implicit : Bool := false
  others : List Decorator := []
  all : List (Nat × Decorator) := []

/-- Reads the decorators of a method, or of a constant or a field when no
`def` follows. `@implicit` may have empty parentheses, or say that the
conversion is deprecated. A second `@staticmethod` or `@implicit` says
nothing new. A `@staticmethod` with arguments is kept too, for its error. -/
def methodDecorators (fuel : Nat) : P MethodDecorators := do
  let all ← decorators fuel
  let ds := all.map (·.2)
  let converts (d : Decorator) := d.name == "implicit" &&
    [none, some [], some [.keyBool "deprecated" true], some [.keyBool "deprecated" false]].contains d.args
  if ← atKw "fn" then fnRemoved
  pure { static := ds.any (·.name == "staticmethod"), implicit := ds.any converts
         others := ds.filter fun d => d != { name := "staticmethod" } && !converts d
         all }

/-- Fails unless the decorators `ds`, just read, each with its line, are right
before the constant or the field that follows: `@doc_hidden`, and
`@deprecated` with its reason before a constant. They say nothing that the
program keeps. -/
def valueDecorators (ds : List (Nat × Decorator)) : P Unit := do
  let constant ← atKw "comptime"
  unless constant || (← atKw "var") do fail "expected a declaration after a decorator"
  for (line, d) in ds do
    let right := match d.name, d.args with
      | "doc_hidden", none | "doc_hidden", some [] => true
      | "deprecated", some [.text _] => constant
      | _, _ => false
    unless right do throw ⟨line, s!"`@{d.name}` before a constant or a field"⟩

/-- Fails at the first `@fieldwise_init` of the decorators `ds` of a struct,
each with its line, unless it stands alone or with the argument `"implicit"`.
The struct is read before, so an error in it comes first. -/
def checkFieldwise (ds : List (Nat × Decorator)) : P Unit := do
  let some (line, d) := ds.find? (·.2.name == "fieldwise_init") | return
  unless [none, some [.text "implicit"]].contains d.args do
    throw ⟨line, "unrecognized argument to 'fieldwise_init' decorator"⟩

end MojoGrimoire.Parse
