import MojoGrimoire.Parse.Words
import MojoGrimoire.Parse.OriginMembers
import MojoGrimoire.Check.PreludeNames

/-!
What a program may write in the place of an origin that is none (#1822): a type, a literal, or the name of
something that has no place. The checker reports each (`MojoGrimoire.Check.namesNoPlace`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads a literal, which is no origin and no place, as the name that stands for it in an origin: its
text, which is the name of no variable. -/
def literalOrigin? : P (Option Name) := do
  let minus := (← peek) == some (.sym "-")
  let written := ((← get).toks.drop (if minus then 1 else 0)).head?.map (·.tok)
  let text := match written with
    | some (.int n) => some (toString n)
    | some (.float _) => some "1.0"
    | some (.str _) => if minus then none else some "\"\""
    | _ => none
  if text.isSome then
    if minus then let _ ← next
    let _ ← next
  return text

/-- Reads the brackets after the name `x` of a generic type of the library, written where an origin
is expected, `List[Int]`. The type is no origin, whatever its arguments are. -/
def appliedOrigin? (x : Name) : P Bool := do
  unless (← atSym "[") && Check.preludeGenerics.contains x || x == "List" do return false
  unless ← acceptSym "[" do return false
  modify fun s => { s with toks := (splitBracket 0 s.toks).2 }
  return true

/-- Reads the names after the first one of an index in an origin, `.a.b`. -/
def indexFields : Nat → P (List Name)
  | 0 => return []
  | fuel + 1 => do
    unless ← acceptSym "." do return []
    return (← memberName) :: (← indexFields fuel)

/-- Reads the index in an origin, `xs[i]`, up to its `]`: a number, or a variable or a field of one. The origin of an
element is the same for each index. -/
def originIndex (fuel : Nat) : P OriginStep := do
  let minus ← acceptSym "-"
  let step ← match ← next with
    | .int _ => pure .index
    | .ident x => if minus then fail "an origin with an index that is no name" else do
      pure (.indexBy (x :: (← indexFields fuel)))
    | _ => fail "an origin with an index that is no name"
  expectSym "]"
  return step

end MojoGrimoire.Parse
