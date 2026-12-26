import MojoGrimoire.Parse.Parser
import MojoGrimoire.Parse.RefCalls
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Parse.Unpacking

/-!
The names that `var`, `ref` and `for` bind: one, or those of a pattern that
takes a tuple (#1332) or a sequence (#1810) apart.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the place `p` is a part of what a call gives. -/
def partOfCall : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p | .index p _ => partOfCall p
  | .deref .. => true

/-- The place that the pattern `e` of a `for` or a `var` stores into: that which a
call finds, for an expression that is none itself. One that is `late` is found
once the value is there (`lateTarget`). -/
def targetPlace (late : Bool) (e : Expr) : P Place := do
  match e with
  | .place p => if late && partOfCall p then callPlace (.call lateTarget [e]) else pure p
  | e => let e := unnamedBraces e; callPlace (if late then .call lateTarget [e] else e)

/-- Whether a name comes next that is the whole part of a pattern: a sign that
ends the part comes after it. -/
def atPartName : P Bool := do
  let some (.ident _) ← peek | return false
  pure <| match ← peek2 with
    | some (.sym s) => [",", ")", "]", "=", ":", ";"].contains s || (augOps.lookup s).isSome
    | some (.ident k) => k == "in"
    | _ => true

/-- Reads what `var`, `ref` or `for` binds, up to the symbol that `stop`
tells, before which a comma may stand: a name, or a pattern `a, (b, c), _` as the tuple literal of its
parts. A part may be any expression, which finds a place only where it
is one. The compiler has no pattern `*b`: its part is a name that no element
of a tuple is bound to, but for a pattern in brackets. `value` reads a place that exists already, as `s.a`, `whole` a part outside of brackets
and `expression` one in them. -/
def namePattern (value whole expression : P Expr) (stop : Tok → Bool) : Nat → P Expr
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
      if ← acceptSym ")" then return .call tupleCall []
      let p ← namePattern value expression expression (· == .sym ")") n
      expectSym ")"
      pure p
    else if ← atSym "[" then
      let start ← get
      let line ← curLine
      let _ ← next
      let ps ← elements n
      expectSym "]"
      -- An element of a list, or a member of it, is no pattern.
      if (← atSym "[") || (← atSym ".") then
        set start
        return ← whole
      if (ps.filter (· matches .call "$star" _)).length > 1 then
        throw ⟨line, "multiple starred expressions in list pattern"⟩
      pure (.call elementsPart ps)
    else if ← acceptSym "*" then pure (.place (.var ("*" ++ (← declName))))
    else if (← peek2) == some (.sym ".") || (← peek2) == some (.sym "[") then
      value
    else if ← atPartName then pure (.place (.var (← declName)))
    else whole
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
      -- After a `var` or `ref` of its own, `*b` is an expression.
      let p ← match p with
        | .call f [.place (.var x)] =>
          if f != starPart && x.startsWith "*" then pure (.place (← callPlace (.call noOperator [.place (.var (x.drop 1).toString)])))
          else pure p
        | p => pure p
      if ← acceptSym "," then return p :: (← elements n)
      return [p]

/-- The callee that marks, as the target of a `for`, an expression that is no
place, into which nothing can be stored. -/
def valuePart : Name := "$value"

/-- Whether `*` stands before a name in the pattern `e`, outside a list: the name
is then read, as that of a variable that exists. -/
def starredName? : Expr → Option Name
  | .place (.var x) => (x.dropPrefix? "*").map (·.toString)
  | .call "$tuple" ps => ps.attach.findSome? fun ⟨p, _⟩ => starredName? p
  | _ => none

/-- Whether the place `p` lies in a literal in brackets, whose parts no variable holds. -/
def inLiteral : Place → Bool
  | .field p _ | .index p _ | .transferred p => inLiteral p
  | .deref _ e => (e matches .list .unknown _)
  | .var _ => false

/-- Reads the target of a `for`, up to its `in`: a pattern, or any other
expression that no comparison is part of, read by `value`. Nothing can be stored into such
a one, which its type tells only later (`callPlace`). -/
def loopPattern (value : P Expr) (pattern : P Expr) : P Expr := do
  let start ← get
  let place : P Expr := do
    let e ← value
    unless ← atKw "in" do fail "expected `in`"
    match e with
    | .place p => pure (if inLiteral p then .call valuePart [e] else e)
    | .call f _ => if f.startsWith "$" then pure (.call valuePart [e]) else pure (.place (← callPlace e))
    | .method .. | .callValue .. => pure (.place (← callPlace e))
    | e => pure (.call valuePart [e])
  match pattern.run start with
  | .ok (p, st) =>
    match st.toks.head?.map (·.tok) == some (.ident "in"), starredName? p with
    | true, some x => do set st; pure (.place (← callPlace (.call noOperator [.place (.var x)])))
    | true, none => do set st; pure p
    | false, _ => match place.run start with
      | .ok (p, st) => do set st; pure p
      | .error _ => do set st; pure p
  | .error e => match place.run start with
    | .ok (p, st) => do set st; pure p
    | .error _ => throw e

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
  | .place (.var "Self") => (targetName, storeTarget (.place (.var "Self")))
  | .place (.var x) => (x, [])
  | .place p =>
    let mark := if h == unpackName then "" else h
    let e := match p with
      | .deref x e => if x.startsWith "$ref" && x != "$refNone" then e else .place p
      | p => .place p
    (targetName ++ mark, storeTarget e mark)
  | .call "$elements" ps =>
    let h := nestedName sequenceName h 0
    -- A view of the elements that `*` takes is a value of its own.
    (h, (elementsInto (if b == .var then .var else .ref) unpackDepth h ps).map fun
      | .refDecl x e => if b != .ref && e matches .place (.index _ (.call "$rest" _)) then .decl x .unknown (some e) else .refDecl x e
      | s => loopTest (b != .ref) s)
  | .call "$value" [e] =>
    (targetName, [.discard e, .decl "_" (Check.indexErrorType (.immutablePlace (.var targetName))) none])
  | .call _ ps => (h, (unpackInto (if b == .var then .var else .ref) unpackDepth h ps).map (loopTest (b != .ref)))
  | _ => ("_", [])

/-- The names that the statements `ss` of a line bind, the last first. -/
def boundIn (ss : List Stmt) : List Name :=
  ss.reverse.filterMap fun
    | .decl x .. | .refDecl x _ => some x
    | _ => none

end MojoGrimoire.Parse
