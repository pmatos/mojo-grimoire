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

/-- The operators between the numbers of an index in an origin. Each gives a number. -/
def indexOperators : List String := ["+", "-", "*", "/", "//", "%", "**", "<<", ">>", "&", "|", "^"]

/-- What gives a value that is no number between the numbers of an index: a `Bool`, or the tuple of two values. -/
def indexJoins : List Tok :=
  (["==", "!=", "<", "<=", ">", ">=", ","].map Tok.sym) ++ ["and", "or", "in", "is"].map Tok.ident

/-- The functions of the library that an index in an origin may call: each gives a number, whatever number, text
or collection it is given. -/
def indexFunctions : List Name := ["len", "abs", "min", "max", "Int"]

/-- What a call takes of the part `p` of an argument: a value of any type. -/
def argumentPart : IndexPart → IndexPart
  | .value path => .mention path
  | p => p

/-- Reads an index in an origin up to its `]` or `)`, as the parts of it that the program declares: `i + 1`,
`xs[i]`, `len(xs)`. A text, also one that `String` makes, is the part `""`. In the arguments of a call, where `called` holds, a comma parts two of them. -/
def indexParts (called : Bool) : Nat → P (List IndexPart)
  | 0 => fail "an index too long"
  | fuel + 1 => do
    let first ← match ← next with
      | .int _ | .float _ => pure []
      | .str _ => pure [.value ["\"\""]]
      | .sym "-" | .sym "+" => return ← indexParts called fuel
      | .sym "(" => do
        let ps ← indexParts false fuel
        expectSym ")"
        pure ps
      | .ident x => do
        if ← acceptSym "(" then
          let args ← if ← atSym ")" then pure [] else indexParts true fuel
          expectSym ")"
          let args := args.map argumentPart
          if indexFunctions.contains x then pure args
          else if x == "String" then pure (args ++ [.value ["\"\""]])
          else if Check.preludeNames.contains x then fail s!"a call of `{x}` in the index of an origin"
          else pure (.result x :: args)
        else
          let path := x :: (← indexFields fuel)
          if ← acceptSym "[" then
            let ps ← indexParts false fuel
            expectSym "]"
            pure (.element path :: ps)
          else pure [.value path]
      | _ => fail "an origin with an index that is no name"
    if ← acceptKw "if" then
      -- Of a conditional value only the test may be no number.
      let test ← indexParts false fuel
      expectKw "else"
      return first ++ test.map argumentPart ++ (← indexParts called fuel)
    let some t ← peek | return first
    if indexOperators.any (t == .sym ·) || called && t == .sym "," then
      let _ ← next
      return first ++ (← indexParts called fuel)
    if indexJoins.contains t then
      let _ ← next
      return first ++ (← indexParts called fuel) ++ [.value ["True"]]
    return first

/-- Reads the index in an origin, `xs[i + 1]`, up to its `]`. The origin of an element is the same for each index. -/
def originIndex (fuel : Nat) : P OriginStep := do
  let parts ← indexParts false fuel
  expectSym "]"
  return if parts.isEmpty then .index else .indexBy parts

end MojoGrimoire.Parse
