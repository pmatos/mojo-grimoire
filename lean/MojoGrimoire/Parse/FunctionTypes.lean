import MojoGrimoire.Core.Formal
import MojoGrimoire.Parse.BracketParams
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Print.Type

/-!
What a function type says beside the types of its parameters and of its result: its effects, and,
for one with parameters in brackets or a `where` (#2504), these. Such a type is the name of its
text, since no value of the running program has it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads `abi("…")` if it is next, and gives its text (#1907), or `abi(.x)`, a
member of `CallingConvention`, which gives `.x`. Any other constant is read with
`value`, where that is given: the compile-time pass finds which one it is. -/
def abiEffect (value : Option (P Expr) := none) : P (Option (String ⊕ Expr)) := do
  unless ← acceptKw "abi" do return none
  unless ← acceptSym "(" do fail "expected '(' after 'abi'"
  let written : P String := do
    let text ← match ← next with
      | .str text => if text.startsWith "." then fail "the text of an `abi`" else pure text
      | .sym "." => pure ("." ++ (← memberName))
      | .ident "CallingConvention" => do expectSym "."; pure ("." ++ (← memberName))
      | _ => fail "an `abi` whose text is not a literal"
    expectSym ")"
    pure text
  match written.run (← get), value with
  | .ok (text, st), _ => do set st; pure (some (.inl text))
  | .error e, none => throw e
  | .error _, some value => do
    let e ← value
    expectSym ")"
    -- A member in parentheses is that member.
    pure (some (match e with
      | .place (.field (.var "CallingConvention") x) => .inl ("." ++ x)
      | e => .inr e))

/-- Reads the effects of a function after its parameters, or with `thin` those
of a function type after its `)`: `raises` and `abi("…")`, and `thin` for a
type, in any order, each at most once. What has the conventions of C cannot be
marked `raises` (#1907). Gives whether a type is `thin` too: one that is not is
a trait (`functionTrait`, #937), and the type of the errors, which `error`
reads after `raises` (#1918). Last comes what `abi` names, when only `value` can read it. -/
def effects (type : Bool) (error : P (Option Ty) := pure none) (value : Option (P Expr) := none) :
    P (Bool × Effect × Option Ty × Option Expr) := do
  let mut thin := false
  let mut raised := none
  let mut raises := false
  let mut abi : Option (String ⊕ Expr) := none
  for _ in [0, 1, 2] do
    -- Only a function type takes a `thin`.
    if ← if type then acceptKw "thin" else pure false then
      if thin then fail "function effect 'thin' was already specified"
      thin := true
    else if ← acceptKw "raises" then
      if raises then fail "function effect 'raises' was already specified"
      raises := true
      raised ← error
    else if let some text ← abiEffect value then
      if abi.isSome then fail "'abi()' effect was already specified"
      abi := some text
  match abi with
  | some (.inr e) => pure (thin, raises, raised, some e)
  | none | some (.inl "Mojo") | some (.inl "mojo") | some (.inl ".mojo") => pure (thin, raises, raised, none)
  | some (.inl "C") | some (.inl "c") | some (.inl ".c") =>
    if raises then fail "'abi(\"C\")' function may not be marked 'raises'"
    pure (thin, .abiC, none, none)
  | some (.inl text) => pure (thin, .abi text, none, none)

/-- The name of the trait of what a call takes as the function type `t` says,
the text of the type (`isFunctionTrait`). -/
def functionTrait : Ty → Name
  | .fn ps r effect =>
    "def(" ++ Print.fnParamsText none ps ++ ")" ++ Print.effectText effect ++ Print.raisedText ps ++
      (if r == .noneType then "" else " -> " ++ Print.tyText r)
  | t => Print.tyText t

/-- Reads the claims after each `where` that is next, with `value`. A claim may have one message,
a string literal: in parentheses with it, or after `else`. Only the text of an error shows it. -/
def claimsOf (value : P Expr) : Nat → P (List Expr)
  | 0 => fail "too many claims"
  | n + 1 => do
    unless ← acceptKw "where" do return []
    let literal := "the message in a 'where' clause must be a string literal"
    let (c, told) ← match ← value with
      | .call "$tuple" [c, .str _] => pure (c, true)
      | .call "$tuple" _ => fail literal
      | c => pure (c, false)
    if ← acceptKw "else" then
      if told then fail "a 'where' clause takes at most one message"
      unless (← value) matches .str _ do fail literal
    return c :: (← claimsOf value n)

/-- The text of the function type that the tokens `ts` after its `def` say, which has brackets or a
claim: with brackets in any case, and with `thin`, if it is that, before the other effects. -/
def openFunctionText (thin : Bool) (ts : List Token) : P Name := do
  let brackets := if ts.head?.any (·.tok == .sym "[") then closedBrackets 0 ts else some ([.sym "[", .sym "]"], ts)
  let some (params, ts) := brackets | fail "expected ']'"
  let some (args, ts) := closedBrackets 0 ts | fail "expected ')'"
  let rest := ts.map (·.tok)
  let rest := if thin then .ident "thin" :: rest.erase (.ident "thin") else rest
  pure ("def" ++ spell none (← spelledNames (params ++ args ++ rest)))

end MojoGrimoire.Parse
