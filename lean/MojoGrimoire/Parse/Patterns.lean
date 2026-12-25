import MojoGrimoire.Parse.Parser
import MojoGrimoire.Parse.RunsCall
import MojoGrimoire.Parse.Unpacking

/-!
The names that `var`, `ref` and `for` bind: one, or those of a pattern that
takes a tuple (#1332) or a sequence (#1810) apart.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The place that the pattern `e` of a `for` or a `var` stores into. Only a `for` has
one that a call finds (`calls`), once more than it has rounds (#1819). -/
def targetPlace (calls : Bool) (e : Expr) : P Place := do
  match e with
  | .place p =>
    if !calls && placeRunsCall p then fail "outside the subset: a pattern with a call in it" else pure p
  | _ => fail "expected a name"

/-- Reads what `var`, `ref` or `for` binds, up to the symbol that `stop`
tells, before which a comma may stand: a name, or a pattern `a, (b, c), _` as the tuple literal of its
parts. In brackets a part may be any expression, which finds a place only where it
is one. The compiler has no pattern `*b`: its part is a name that no element
of a tuple is bound to, but for a pattern in brackets. `value` reads a place that exists already, as `s.a`. -/
def namePattern (value expression : P Expr) (stop : Tok → Bool) : Nat → P Expr
  | 0 => fail "a pattern too long"
  | n + 1 => do
    let first ← part n
    if ← atSym "," then return .call tupleCall (first :: (← rest n)) else return first
where
  /-- Reads one part of a pattern. -/
  part (n : Nat) : P Expr := do
    if ← acceptKw "var" then
      match ← bare n with
      | .call "$var" [p] => pure (.call varPart [p])
      | p => pure (.call varPart [p])
    else if ← acceptKw "ref" then pure (.call refPart [← bare n])
    else bare n
  /-- Reads one part after a `var` of its own. -/
  bare (n : Nat) : P Expr := do
    if ← acceptSym "(" then
      let p ← namePattern value expression (· == .sym ")") n
      expectSym ")"
      pure p
    else if ← atSym "[" then
      let line ← curLine
      let _ ← next
      let ps ← elements n
      expectSym "]"
      if (ps.filter (· matches .call "$star" _)).length > 1 then
        throw ⟨line, "multiple starred expressions in list pattern"⟩
      pure (.call elementsPart ps)
    else if ← acceptSym "*" then pure (.place (.var ("*" ++ (← declName))))
    else if (← peek2) == some (.sym ".") || (← peek2) == some (.sym "[") then
      value
    else pure (.place (.var (← declName)))
  /-- Reads one part of a pattern in brackets. -/
  inBrackets (n : Nat) : P Expr := do
    let opens := (← peek).any fun t => [.sym "(", .sym "[", .sym "*", .ident "var", .ident "ref"].contains t
    let named := (← peek) matches some (.ident _) && (← peek2).any fun t => [.sym ",", .sym "]"].contains t
    if opens || named then part n else expression
  /-- Reads the parts after the first, where a comma may follow the last. -/
  rest : Nat → P (List Expr)
    | 0 => fail "a pattern too long"
    | n + 1 => do
      unless ← acceptSym "," do return []
      if (← peek).any stop then return []
      let p ← part n
      pure (p :: (← rest n))

  /-- Reads the parts of a pattern in brackets, where a comma may follow the last
  and one part may be `*` and what takes the other elements. -/
  elements : Nat → P (List Expr)
    | 0 => fail "a pattern too long"
    | n + 1 => do
      if ← atSym "]" then return []
      let p ← if ← acceptSym "*" then pure (.call starPart [← part n]) else inBrackets n
      if ← acceptSym "," then return p :: (← elements n)
      return [p]

/-- Reads how a `for` binds its names, before them. -/
def loopKeyword : P LoopBinding := do
  if ← acceptKw "var" then pure .var
  else if ← acceptKw "ref" then pure .ref
  else pure .plain

/-- How a `for` binds the pattern `bound`, and the pattern, where a `var` of its
own in front of the whole pattern counts as the one after `for`. -/
def ownBinding (b : LoopBinding) : Expr → LoopBinding × Expr
  | .call "$var" [p] => (.var, p)
  | p => (b, p)

/-- Whether the place `p` is a variable or a field of one, which nothing has to find. -/
def isField : Place → Bool
  | .var _ => true
  | .field p _ => isField p
  | _ => false

/-- The statements that start the body of a `for` which assigns each value to `e`
(#1819). A place that an index or a call finds is first bound to a reference
(`placeName`), since it is found once in each round. `mark` tells the hidden
names from those of another loop. -/
def storeTarget (e : Expr) (mark : Name := "") : List Stmt :=
  let value : Expr := .place (.var (targetName ++ mark))
  let found := [.refDecl (placeName ++ mark) e, .assign (.var (placeName ++ mark)) value]
  match e with
  | .place p => if isField p then [.assign p value] else found
  | _ => found

/-- The variable that a `for` which binds the pattern `bound` as `b` says gives
each element, and the statements that take the element apart, a tuple or a sequence held by
a hidden variable, `h` for a tuple, or that store it into a place that exists already.
Another `h` than that of a `for` marks the other hidden names too. -/
def loopTarget (b : LoopBinding) (bound : Expr) (h : Name := unpackName) : Name × List Stmt :=
  match bound with
  | .place (.var x) => (x, [])
  | .place p =>
    let mark := if h == unpackName then "" else h
    (targetName ++ mark, storeTarget (.place p) mark)
  | .call "$elements" ps =>
    let h := nestedName sequenceName h 0
    -- A view of the elements that `*` takes is a value of its own.
    (h, (elementsInto (if b == .var then .var else .ref) unpackDepth h ps).map fun
      | .refDecl x e => if e matches .place (.index _ (.call "$rest" _)) then .decl x .unknown (some e) else .refDecl x e
      | s => s)
  | .call _ ps => (h, unpackInto (if b == .var then .var else .ref) unpackDepth h ps)
  | _ => ("_", [])

/-- The names that the statements `ss` of a line bind, the last first. -/
def boundIn (ss : List Stmt) : List Name :=
  ss.reverse.filterMap fun
    | .decl x .. | .refDecl x _ => some x
    | _ => none

end MojoGrimoire.Parse
