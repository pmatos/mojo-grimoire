import MojoGrimoire.Check.Operators
import MojoGrimoire.Parse.Constants
import MojoGrimoire.Parse.Expr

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

/-- The names in the expression `e` of an argument, as far as its operators and
calls lead. -/
def argNames : Expr → List Name
  | .place (.var x) => [x]
  | .unary _ a => argNames a
  | .binary _ a b => argNames a ++ argNames b
  | .call f es => (if f.startsWith "$" then [] else [f]) ++ es.attach.flatMap fun ⟨e, _⟩ => argNames e
  | _ => []

/-- The integer that the expression `e` of an argument gives, if it is made of
integers and of the constants `cs` that are such. -/
def argInt (cs : List CtConst) : Expr → Option Int
  | .place (.var x) => ((cs.find? (·.name == x)).bind (·.value)).bind Check.constInt
  | .int n => some n
  | .unary .neg a => (argInt cs a).map (- ·)
  | .binary .pow a b => do pure ((← argInt cs a) ^ (← argInt cs b).toNat)
  | .binary .shiftLeft a b => do pure ((← argInt cs a) * 2 ^ (← argInt cs b).toNat)
  | .binary op a b => do pure ((← op.arith) (← argInt cs a) (← argInt cs b))
  | _ => none

/-- Whether the next token ends an argument of a decorator. -/
def argEnds (t : Option Tok) : Bool := t == some (.sym ",") || t == some (.sym ")")

/-- Reads one argument of a decorator. -/
def decoratorArg (n : Nat) : P DecoratorArg := do
  if ← acceptSym "." then return .level (← memberName)
  match ← peek, ← peek2 with
  | some (.str s), some t => if argEnds (some t) then let _ ← next; return .text s
  | some (.ident "InlineLevel"), some (.sym ".") =>
    let _ ← next
    let _ ← next
    return .level (← memberName)
  | some (.ident k), some (.sym "=") =>
    let _ ← next
    let _ ← next
    if argEnds (← peek2) then
      match ← peek with
      | some (.str s) => let _ ← next; return .keyText k s
      | some (.ident "True") => let _ ← next; return .keyBool k true
      | some (.ident "False") => let _ ← next; return .keyBool k false
      | some (.ident x) => let _ ← next; return .keyName k x
      | _ => pure ()
    let _ ← expr n
    return .keyOther k
  | _, _ => pure ()
  let e ← expr n
  if let .bool b := e then return .other [if b then "True" else "False"]
  return ((argInt (← get).constants e).map .number).getD (.other (argNames e))

/-- Reads the arguments of a decorator, after its `(` and up to its `)`. A
comma may follow the last. -/
def decoratorArgs : Nat → P (List DecoratorArg)
  | 0 => fail "too many arguments of a decorator"
  | n + 1 => do
    if ← acceptSym ")" then return []
    let a ← decoratorArg n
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
    let short := (do let a ← decoratorArg n; if ← ends then pure a else fail "").run st
    let a ← match short with
      | .ok (.number _, _) | .ok (.other _, _) | .error _ => do pure (.value (← memberValue (.struct "InlineLevel") (expr fuel) fuel))
      | .ok (a, st) => do set st; pure a
    if ← acceptSym "," then return a :: (← levelArgs fuel n)
    expectSym ")"
    return [a]

/-- The decorator that says which values must be destroyed by a call. It is outside
the model. -/
def outsideDecorators : List Name := ["explicit_destroy"]

/-- Reads the decorators before a declaration, each on a line of its own, and
gives the line of each. A name with a `.` in it, before arguments, stands for its
first part, which nothing declares. `outsideDecorators` are outside the model. -/
def decorators : Nat → P (List (Nat × Decorator))
  | 0 => fail "too many decorators"
  | n + 1 => do
    let line ← curLine
    unless ← acceptSym "@" do return []
    let x ← name
    if ← acceptSym "." then
      let _ ← memberName
      unless ← atSym "(" do fail "invalid expression in decorator"
    let args ← if ← acceptSym "(" then some <$> (if x == "inline" then levelArgs n n else decoratorArgs n) else pure none
    let d : Decorator := { name := x, args }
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

/-- Fails unless the decorators `ds`, just read, each with its line, may stand before
the constant or the field that follows: `@doc_hidden`, and before a constant those
that say who may use it, which the program keeps to check their arguments.
`owner` is the struct or the trait around it. -/
def valueDecorators (owner : Option Name) (ds : List (Nat × Decorator)) : P Unit := do
  let constant ← atKw "comptime"
  unless constant || (← atKw "var") do fail "expected a declaration after a decorator"
  let uses (d : Decorator) := constant && ["deprecated", "stable", "unavailable"].contains d.name
  for (line, d) in ds do
    unless uses d || d.name == "doc_hidden" && [none, some []].contains d.args do
      throw ⟨line, s!"`@{d.name}` before a constant or a field"⟩
  let kept := (ds.map (·.2)).filter uses
  if let some (.ident x) := ← peek2 then
    unless kept.isEmpty do modify fun s => { s with decorators := s.decorators ++ [(constantKey owner x, kept)] }

/-- Fails at the first `@fieldwise_init` of the decorators `ds` of a struct,
each with its line, unless it stands alone or with the argument `"implicit"`.
The struct is read before, so an error in it comes first. -/
def checkFieldwise (ds : List (Nat × Decorator)) : P Unit := do
  let some (line, d) := ds.find? (·.2.name == "fieldwise_init") | return
  unless [none, some [.text "implicit"]].contains d.args do
    throw ⟨line, "unrecognized argument to 'fieldwise_init' decorator"⟩

end MojoGrimoire.Parse
