import MojoGrimoire.Parse.PointerSyntax
import MojoGrimoire.Parse.Words
import MojoGrimoire.Core.TextView

/-!
The parsing of the parts of the types of views (#1225): whether the view may
change its elements, and its origin.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the name of the type of a view of a text with no origin in brackets,
if one is next with one of `ends` after it: as the type of the parts of a value,
of a field or of a variable without a first value, it is no whole type (#1820). -/
def bareTextView (ends : List Tok) : P (Option Name) := do
  match (← get).toks with
  | ⟨.ident x, _⟩ :: ⟨t, _⟩ :: _ =>
    if ["StringSpan", "StringSlice"].contains x && ends.contains t then
      let _ ← next
      return some x
    return none
  | _ => return none

/-- What the name `s` of a type of views says that they may do to their
elements, when it is one: `MutSpan` and `ImmSpan` are `Span` with its `mut`
given (#1225). -/
def viewName? : Name → Option ViewAccess
  | "Span" => some .inferred
  | "MutSpan" => some .changing
  | "ImmSpan" => some .reading
  | _ => none

/-- Reads `mut=True,` or `mut=False,` at the start of the arguments of the
type of a view, if it is there. -/
def viewMut : P (Option ViewAccess) := do
  unless (← atKw "mut") && (← peek2) == some (.sym "=") do return none
  let _ ← next
  let _ ← next
  let access ← if ← acceptKw "True" then pure ViewAccess.changing
    else if ← acceptKw "False" then pure .reading
    else fail "a `mut` that is no constant"
  expectSym ","
  return some access

/-- Reads the rest of a place in an origin, its fields and its elements at
constant indices, which the origin of the whole stands for. The origin of a
field that is a list or a text is not the one of its elements either. -/
def originPath (inside : Bool) : Nat → P Unit
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    if ← acceptSym "." then
      originPath ((← memberName) == "origin") fuel
    else if ← acceptSym "[" then
      let .int _ ← next | fail "an origin with an index that is no constant"
      expectSym "]"
      originPath true fuel
    else unless inside do fail "a view with the origin of a whole field"

/-- Reads the places of `origin_of(…)`, after its `(` and up to its `)`,
each as the name that it starts from. The origin of a whole variable is not
the origin of its elements, which a view of it has. -/
def originPlaces : Nat → P (List Name)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    let x ← name
    unless (← atSym ".") || (← atSym "[") do fail "a view with the origin of a whole variable"
    originPath false fuel
    if ← acceptSym "," then return x :: (← originPlaces fuel)
    expectSym ")"
    return [x]

/-- Reads the origin of the type of a view: `_`, which leaves it to the
value, `origin_of(…)`, the origin of another view, `s.origin`, or one that
names no variable (`untrackedName?`). -/
def viewOrigin (fuel : Nat) : P (Option (List Name)) := do
  if ← acceptKw "_" then return none
  let x ← name
  if x == "origin_of" then
    expectSym "("
    return some (← originPlaces fuel)
  if let some o ← untrackedName? x then return some [o]
  expectSym "."
  unless ← acceptKw "origin" do fail "an origin that is no place's"
  return some [x]

/-- Reads the rest of the type of a view of a text that `x` names,
`StringSpan[o]`: its origin, which is left to the value when it is not
written. The origin of what never dies makes it `StaticString` (#1820). The
old name `StringSlice` stays a name, one that no program can write, until the
declarations are known. -/
def textView (x : Name) (fuel : Nat) : P Ty := do
  unless ← acceptSym "[" do return if x == "StringSlice" then .struct "StringSlice[]" else textSpan
  let _ ← viewMut
  if let some (_, o) := ← namedByParam fuel (text := true) then return .listIter (.struct "$text") (.held .reading o)
  if let some (.ident x) ← peek then
    if ["ImmStaticOrigin", "StaticConstantOrigin"].contains x && (← peek2) == some (.sym "]") then
      let _ ← next
      let _ ← next
      return .struct "StaticString"
  if (← get).inHolder then
    let (_, o) ← pointerOrigin fuel
    expectSym "]"
    return .listIter (.struct "$text") (.held .reading o)
  let os ← viewOrigin fuel
  expectSym "]"
  modify fun s => { s with viewOrigin := os }
  return textSpan

end MojoGrimoire.Parse
