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

/-- The operators between the values of an index, the loosest first. Those in one list bind alike, from the left. -/
def indexLevels : List (List Tok) :=
  let syms (xs : List String) : List Tok := xs.map .sym
  [[.ident "or"], [.ident "and"], syms ["<", "<=", ">", ">=", "==", "!="] ++ [.ident "in", .ident "is", .ident "not"], syms ["|"],
   syms ["^"], syms ["&"], syms ["<<", ">>"], syms ["+", "-"], syms ["*", "/", "//", "%", "@"]]

/-- Whether an index may call the function `x`, as far as its name tells: one of the program, or one of the library whose
result `MojoGrimoire.Check.libraryType` gives. -/
def indexCalls (x : Name) : Bool :=
  !Check.preludeNames.contains x || indexFunctions.contains x || (NumTy.ofName? x).isSome

/-- Reads the operator `op` that was seen at the comparisons' level, and gives its text and whether the result is
turned round: `not in` and `is not` are `in` and `is` turned round. -/
def comparisonWords : Tok → P (String × Bool)
  | .ident "not" => do expectKw "in"; pure ("in", true)
  | .ident "is" => do if ← acceptKw "not" then pure ("is", true) else pure ("is", false)
  | .ident x | .sym x => pure (x, false)
  | _ => fail "an operator in the index of an origin"

mutual

/-- Reads an index in an origin, or a part of one that may be any value: `a if t else b`, or an operation. -/
def indexTerm : Nat → P IndexExpr
  | 0 => fail "an index too long"
  | fuel + 1 => do
    let value ← indexOperation fuel indexLevels
    unless ← acceptKw "if" do return value
    let test ← indexOperation fuel indexLevels
    expectKw "else"
    return .choice value test (← indexTerm fuel)

/-- Reads the operations of the levels `levels` (`indexLevels`) and of those that bind tighter. -/
def indexOperation : Nat → List (List Tok) → P IndexExpr
  | 0, _ => fail "an index too long"
  | fuel + 1, [] => do
    for op in ["-", "+", "~"] do
      if ← acceptSym op then return .unary op (← indexOperation fuel [])
    let value ← indexPostfix fuel (← indexAtom fuel)
    if ← acceptSym "**" then return .binary "**" value (← indexOperation fuel [])
    return value
  | fuel + 1, level :: levels => do
    if level.contains (.ident "is") then
      if ← acceptKw "not" then return .unary "not" (← indexOperation fuel (level :: levels))
    indexChain fuel level levels (← indexOperation fuel levels) none

/-- Reads what follows `left` among the operators `level`. A comparison compares with the last value `last` of the
chain that it is in: `a < b < c` is `a < b and b < c`. -/
def indexChain : Nat → List Tok → List (List Tok) → IndexExpr → Option IndexExpr → P IndexExpr
  | 0, _, _, _, _ => fail "an index too long"
  | fuel + 1, level, levels, left, last => do
    let some op ← peek | return left
    unless level.contains op do return left
    let _ ← next
    let (word, turned) ← comparisonWords op
    let right ← indexOperation fuel levels
    let made : IndexExpr := .binary word (last.getD left) right
    let made := if turned then .unary "not" made else made
    let compared := level.contains (.ident "is")
    let made := if compared && last.isSome then .binary "and" left made else made
    indexChain fuel level levels made (if compared then some right else none)

/-- Reads what may follow the value `value` directly: a field, a call of a method, or a subscript. -/
def indexPostfix : Nat → IndexExpr → P IndexExpr
  | 0, _ => fail "an index too long"
  | fuel + 1, value => do
    if ← acceptSym "." then
      let name ← memberName
      if ← acceptSym "(" then return ← indexPostfix fuel (.method value name (← indexArguments fuel ")"))
      return ← indexPostfix fuel (.field value name)
    if ← acceptSym "[" then
      let i ← indexSlice fuel
      expectSym "]"
      return ← indexPostfix fuel (.element value i)
    return value

/-- Reads a value with no operator before it or after it. -/
def indexAtom : Nat → P IndexExpr
  | 0 => fail "an index too long"
  | fuel + 1 => do
    match ← next with
    | .int n => return .number (toString n)
    | .float _ => return .number "1.5"
    | .str _ => return .text
    | .sym "[" => return .list (← indexArguments fuel "]")
    | .sym "{" => return (← indexEntries fuel)
    | .sym "(" => do
      if ← acceptSym ")" then return .tuple .none
      let value ← indexTerm fuel
      if ← acceptSym ")" then return value
      expectSym ","
      return .tuple (.arg "" value (← indexArguments fuel ")"))
    | .ident x =>
      if x == "True" || x == "False" then return .truth (x == "True")
      unless ← acceptSym "(" do return .var x
      unless indexCalls x do fail s!"a call of `{x}` in the index of an origin"
      return .call x (← indexArguments fuel ")")
    | _ => fail "an origin with an index that is no value"

/-- Reads values up to the bracket `close` and that bracket: the arguments of a call, or the elements of a list or a
tuple. -/
def indexArguments : Nat → String → P IndexExpr
  | 0, _ => fail "an index too long"
  | fuel + 1, close => do
    if ← acceptSym close then return .none
    let keyword ← match ← peek, ← peek2 with
      | some (.ident x), some (.sym "=") => do
        let _ ← next
        let _ ← next
        pure x
      | _, _ => pure ""
    let value ← indexTerm fuel
    if ← acceptSym "," then return .arg keyword value (← indexArguments fuel close)
    expectSym close
    return .arg keyword value .none

/-- Reads the elements of a set, which a list of them stands for, or of a dictionary, which a tuple does, and the
closing `}`. -/
def indexEntries : Nat → P IndexExpr
  | 0 => fail "an index too long"
  | fuel + 1 => do
    if ← acceptSym "}" then return .tuple .none
    let value ← indexTerm fuel
    if ← acceptSym ":" then
      let other ← indexTerm fuel
      let rest ← if ← acceptSym "," then indexEntries fuel else do expectSym "}"; pure .none
      return .tuple (.arg "" value (.arg "" other (match rest with | .tuple es => es | _ => .none)))
    if ← acceptSym "," then return .list (.arg "" value (← indexArguments fuel "}"))
    expectSym "}"
    return .list (.arg "" value .none)

/-- Reads what stands in the brackets of a subscript, up to its `]`: a value, a slice, or the arguments of
`__getitem__`: several of these, or one with a keyword. -/
def indexSlice : Nat → P IndexExpr
  | 0 => fail "an index too long"
  | fuel + 1 => do
    let keyword ← match ← peek, ← peek2 with
      | some (.ident x), some (.sym "=") => do
        let _ ← next
        let _ ← next
        pure x
      | _, _ => pure ""
    let start ← if ← atSym ":" then pure (.var "") else indexTerm fuel
    let value ← if ← atSym ":" then (.span <| .arg "" start ·) <$> indexBounds fuel else pure start
    if ← acceptSym "," then
      if ← atSym "]" then return if keyword == "" then value else .arg keyword value .none
      let rest ← indexSlice fuel
      return .arg keyword value (if rest matches .arg .. then rest else .arg "" rest .none)
    return if keyword == "" then value else .arg keyword value .none

/-- Reads the bounds of a slice that follow its start, each after a `:`. -/
def indexBounds : Nat → P IndexExpr
  | 0 => fail "an index too long"
  | fuel + 1 => do
    unless ← acceptSym ":" do return .none
    let bound ← if (← atSym ":") || (← atSym "]") || (← atSym ",") then pure (.var "") else indexTerm fuel
    return .arg "|" bound (← indexBounds fuel)

end

/-- Reads the index in an origin, `xs[i + 1]`, up to its `]`. The origin of an element is the same for each index. -/
def originIndex (fuel : Nat) : P OriginStep := do
  let i ← indexSlice fuel
  expectSym "]"
  return .indexBy i

end MojoGrimoire.Parse
