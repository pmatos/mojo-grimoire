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

/-- Reads the origin of the type of a view: `_`, which leaves it to the
value, the origin of another view, `s.origin`, or one that
names no variable (`untrackedName?`). -/
def viewOrigin : P (Option (List Name)) := do
  if ← acceptKw "_" then return none
  let x ← name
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
  if (← get).inHolder || (← atKw "origin_of") then
    let (_, o) ← pointerOrigin fuel
    expectSym "]"
    return ← boundArgument (.listIter (.struct "$text") (.held .reading o))
  let os ← viewOrigin
  expectSym "]"
  modify fun s => { s with viewOrigin := os }
  return textSpan

/-- Reads a type argument with `p`. One that is the type of a view is
outside the model, which does not follow what a view shows through a value
that holds it (#1225), but for the views of a text in a list when `listed`
(#1820), and for the types that a function of the library takes. -/
def heldType (p : P Ty) (listed := false) : P Ty := do
  if let some x ← bareTextView [.sym "]", .sym ","] then return .struct x
  let t ← p
  if t matches .listIter _ (.view _) && !(listed && isTextSpan t) && !(← get).library then fail "a type whose values hold views"
  pure t

end MojoGrimoire.Parse
