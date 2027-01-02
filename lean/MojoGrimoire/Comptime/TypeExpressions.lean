import MojoGrimoire.Comptime.OpenTypes
import MojoGrimoire.Comptime.VariableTypes
import MojoGrimoire.Check.Resolve

/-!
What an expression is that stands where a type does (#1596).

Such a type is named by the text of the expression in parentheses
(`MojoGrimoire.Parse.expressionAsType`) until the pass comes to it. `A if c else B`
is the type that `c` picks, and both must be types. Any other expression is what it
is elsewhere: a value, which is no type, or an error of its own.

Where a declaration is checked for any values of its parameters, a condition may be
unknown. The type is then one with the traits that both types have.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Rejects the value `v` that stands for an error, with that error, and gives whether
it stands for one that a statement of its own shows. -/
def rejectMarked (sc : Scope) (v : Expr) : M Bool := do
  let marks := (← get).marks
  let own := (markIn? [v]).bind fun
    | .call m _ => marks.lookup m
    | _ => none
  match own with
  | none => pure false
  | some .failedEvaluation => pure true
  | some why => reject sc why

/-- Rejects a name in the expression `e` that nothing declares. -/
def rejectUnknown (r : Reader) (sc : Scope) (e : Expr) : M Unit := do
  let st ← get
  for y in argNames e do
    if y != "None" && (sc.names.lookup y).isNone && (← r.known sc (.var y)).isNone then
      if let some y := unknownIn st (.struct y) then reject sc (.unknownVariable y)

/-- What the expression named `x` is in the scope `sc`. -/
def typeExpression (r : Reader) (sc : Scope) (x : Name) : M Meaning := do
  let some e := writtenExpression? x | outside "an expression in the place of a type that cannot be read"
  let sc := { sc with static := true }
  if e matches .call "$var" _ | .call "$ref" _ then reject sc (.invalidType .unknown)
  let .call "$if" [c, a, b] := e | do
    if ← needsVariable r sc e then rejectVariable r sc e
    r.meaning sc .unknown e
  -- The condition comes first, of any type that a condition may have.
  let .value v _ ← r.meaning sc .bool (.call condCall [c, .bool true, .bool false]) | reject sc (.typeMismatch .bool .unknown)
  let _ ← rejectMarked sc v
  let first ← r.meaning sc .unknown a
  let second ← r.meaning sc .unknown b
  match first, second with
  | .type t, .type u =>
    if t == u then return first
    let truth (b : Bool) := v == .bool b || v == .call "Bool" [.bool b]
    -- Whether a text is empty is not asked at compile time.
    unless c matches .str _ do
      if truth true then return first
      if truth false || !(← get).checking then return second
    let st ← get
    return .type (← unknownType s!"{Print.exprText 0 v} if {Print.tyText t} else {Print.tyText u}" (preludeTraits.filter fun k => meets st t k && meets st u k))
  -- A name that the condition lacks comes before an arm that is no type (#1595).
  | .type _, _ => rejectUnknown r sc c; notType sc b
  | _, .type _ => rejectUnknown r sc c; notType sc a
  | _, _ => r.meaning sc .unknown e

/-- Rejects the arguments `ts` of the generic type `g` of the library when there is one
too many, once their names are resolved, whatever each one is (`typeSlots?`). An
`IndexList` may have the type of its numbers after its size. -/
def checkCount (r : Reader) (sc : Scope) (g : Name) (ts : List Ty) : M Unit := do
  let some slots := typeSlots? g | return
  if ts.length ≤ (if g == "IndexList" then 2 else slots.length) then return
  for t in ts do
    if let .struct s := t then rejectUnknown r sc (.place (.var s))
  reject sc (.arityMismatch g slots.length ts.length)

/-- Rejects the constant, the parameter in brackets or the expression named `x` as
an argument in brackets that must be a type, if it is a value: with the error of the
value, if it has one, or of a name in it that nothing declares. -/
def rejectValue (r : Reader) (sc : Scope) (x : Name) : M Unit := do
  match ← r.known sc (.var x) with
  | some (.value e _) =>
    rejectUnknown r sc (if isTypeExpression x then (writtenExpression? x).getD e else e)
    unless ← rejectMarked sc e do reject sc (.typeMismatch (.struct "AnyType") (.struct x))
  | some (.traits ks) => rejectTraits sc ks
  | _ => pure ()

/-- The type `t` where it is an argument in brackets itself: one with open
parameters is none there. -/
def elementTy (r : Reader) (sc : Scope) (t : Ty) : M Ty := do
  if t == .struct hasherName then return t
  if let some x := unboundHead? t then rejectUnknown r sc (.place (.var x))
  if let .struct s := t then
    unless s.startsWith "$" do rejectValue r sc s
    if s == "_" || (libraryParams? (← get).source (openedName s)).isSome || !s.startsWith "$" && ((← r.known sc (.var s)) matches some (.family ..)) then
      reject sc (.typeMismatch (.struct "AnyType") t)
  let t ← r.ty sc t
  if omitsOrigin (← get).source t then reject sc (.typeMismatch (.struct "AnyType") t)
  readAll [.type t]
  pure t

end MojoGrimoire.Comptime
