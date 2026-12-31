import MojoGrimoire.Parse.Params
import MojoGrimoire.Parse.BracketParams
import MojoGrimoire.Core.Closure
import MojoGrimoire.Parse.PointerSyntax

/-!
The parsing of the heads of functions inside functions (#937).

The capture list of a `def` in a block stands in braces after its
parameters and `raises`, and before `->`. An entry is `imm`, `mut`, `ref` or
`var` with a variable, or alone for the variables that the body uses; `x`
alone is `imm x`, and `^` after a variable, or after `var`, moves. What an
entry may name is not checked here (`MojoGrimoire.Comptime`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The words that start an entry of a capture list. -/
def captureModes : List Name := ["imm", "mut", "ref", "var", "read"]

/-- Skips the rest of a capture list, up to its `}`, and tells whether there is one. -/
def restOfCaptures : Nat → P Bool
  | 0 => fail "a capture list too long"
  | n + 1 => do
    if ← acceptSym "}" then return true
    if (← peek).isNone then return false
    let _ ← next
    restOfCaptures n

/-- The capture list of the one entry `c`, which is no variable: the list has no other error. -/
def notCaptures (c : Capture) : Bool := !(c.target matches none | some (.place _))

/-- Reads the entries of a capture list after its `{`, up to its `}`, with
`value` as the reader of an expression. An entry that is followed by neither `,` nor `}` names no
variable, whatever it starts with, such as `x: Int` and `deinit x`, and nothing after it is read. -/
def captures (value : P Expr) : Nat → P (List Capture)
  | 0 => fail "a capture list too long"
  | n + 1 => do
    if ← acceptSym "}" then return []
    let ends (t : Option Tok) : Bool := t == some (.sym ",") || t == some (.sym "}")
    let c : Capture ← match ← peek with
      | some (.ident m) =>
        if captureModes.contains m then do
          let _ ← next
          if ends (← peek) then pure { mode := m }
          else if m == "var" && (← atSym "^") && ends (← peek2) then
            let _ ← next
            pure { mode := "var^" }
          else if m == "var" && (← atSym "^") then
            let _ ← next
            pure { mode := "var^", target := some (← named) }
          else match ← named with
            | .transfer p => pure { mode := m ++ "^", target := some (.place p) }
            | e => pure { mode := m, target := some e }
        else entry
      | _ => entry
    if ← acceptSym "," then
      let cs ← captures value n
      return if cs.any notCaptures && !notCaptures c then cs.filter notCaptures else c :: cs
    unless ← atSym "}" do
      let here ← get
      unless ← restOfCaptures n do
        set here
        expectSym "}"
      return [{ mode := "imm", target := some (.call "len" []) }]
    expectSym "}"
    return [c]
where
  /-- Reads what an entry names, which starts with a name. -/
  named : P Expr := do
    unless (← peek) matches some (.ident _) do fail "expected a name in a capture list"
    value
  /-- Reads an entry with no word before it. -/
  entry : P Capture := do
    match ← named with
    | .transfer p => pure { mode := "var^", target := some (.place p) }
    | e => pure { mode := "imm", target := some e }

/-- Runs `p`, which reads the parameters of a function inside another, and
gives what it leaves in the state for the function around it back to that. -/
def withOwnParams {α : Type} (p : P α) : P α := do
  let st ← get
  set { st with paramDefaults := [], paramCount := 0, paramMarkers := {}, ellipsis := none }
  let r ← p
  modify fun s => { s with
    paramDefaults := st.paramDefaults, paramCount := st.paramCount, paramMarkers := st.paramMarkers
    ellipsis := st.ellipsis }
  pure r

/-- Reads `raises` with the type of the errors (#1918) and `abi("…")`, when they are written. -/
def nestedRaising (type : P Ty) : P Raising := do
  let (_, effect, error, _) ← effects false do
    match ← peek with
    | some (.ident x) => if x == "where" || (x == "abi" && (← peek2) == some (.sym "(")) then pure none else some <$> type
    | _ => pure none
  pure (match error with
    | some t => .error t
    | none => .ofEffect effect)

/-- Reads the effects, a capture list, and `->` with the type of the result,
after the parameters of the head `h`. -/
def nestedRest (value : Nat → P Expr) (type : Nat → P Ty) (h : NestedHead) (n : Nat) : P NestedHead := do
  let raises ← nestedRaising (type n)
  let captures ← if ← acceptSym "{" then some <$> captures (value n) n else pure none
  let h := { h with raises, captures }
  unless ← acceptSym "->" do return h
  let origin ← if ← acceptKw "ref" then
      expectSym "["
      some <$> refPlaces [] n
    else pure none
  let result ← withLocals (h.params.map (bareName ·.name)) (type n)
  pure { h with origin, result }

/-- Reads the head of a `def` in a block, after its `def`. -/
def nestedHead (value : Nat → P Expr) (type : Nat → P Ty) (brackets : Nat → P (List CtParam)) (n : Nat) :
    P NestedHead := withOwnParams do
  let name ← nonDiscardName
  let brackets ← if ← acceptSym "[" then brackets n else pure []
  expectSym "("
  let params ← params value type none false n true
  let { paramDefaults := defaults, .. } ← get
  let markers := (← get).paramMarkers.written params
  unless markers.refs.isEmpty do fail "a `ref` with an origin in a nested function"
  let h ← nestedRest value type { name, brackets, params, defaults, markers } n
  let claims ← if ← acceptKw "where" then do pure [← value n] else pure []
  pure { h with claims }

/-- Reads the parameters of a `lambda` with no parentheses, up to what stands
after them. -/
def bareParams : Nat → P (List Param)
  | 0 => fail "too many parameters"
  | n + 1 => do
    if (← atSym ":") || (← atSym "->") || (← atSym "{") then return []
    let x ← nonDiscardName
    let p : Param := ⟨.read, x, .unknown⟩
    if ← acceptSym "," then return p :: (← bareParams n)
    return [p]

/-- Reads a `lambda` after its keyword. Its body is an expression, or an
assignment, which is no error of the form. -/
def lambdaRest (value : Nat → P Expr) (type : Nat → P Ty) (brackets : Nat → P (List CtParam)) (n : Nat) :
    P Expr := withOwnParams do
  let brackets ← if ← acceptSym "[" then brackets n else pure []
  let (params, defaults, markers) ← if ← acceptSym "(" then
      let ps ← params value type none false n true
      let st ← get
      pure (ps, st.paramDefaults, st.paramMarkers.written ps)
    else pure (← bareParams n, [], {})
  let h ← nestedRest value type { name := "lambda", brackets, params, defaults, markers, result := .unknown } n
  expectSym ":"
  let body ← withLocals (params.map (bareName ·.name)) (value n)
  if (body matches .place _) && (← atSym "=") then
    expectSym "="
    return lambdaExpr h (.call lambdaSet [body, ← value n])
  pure (lambdaExpr h body)

end MojoGrimoire.Parse
