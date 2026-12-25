import MojoGrimoire.Parse.PlainType
import MojoGrimoire.Core.Pattern

/-!
The parsing of patterns (#1810).

A comma binds loosest in a pattern, then `as`, then `|`. A name always binds,
even one that a variable or a type has, and after `var` or `ref` every name
of a pattern in parentheses is bound so. `==` reads one operand. A pattern
is the expression that `MojoGrimoire.Core.Pattern` describes; what is an
expression but no pattern, such as `1 + 2`, is read as `$value(e)`, which has
no meaning as a pattern.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether a pattern may end before the token `t`. -/
def endsPattern : Tok → Bool
  | .sym s => ["|", ",", ")", "]", "}", ":", "="].contains s
  | .ident x => x == "if" || x == "as"
  | .newline => true
  | _ => false

/-- The pattern that is the name `x`, before its names are numbered
(`numberNames`): `_` matches anything. -/
def namedPattern (k : BindingKind) (x : Name) : Expr :=
  if x == "_" then .call "$any" [] else .call k.callee [.str x]

/-- The type that the name `x` writes before a pattern in parentheses. -/
def patternType (x : Name) : Ty :=
  if x == "Int" then .int else if x == "Bool" then .bool else if x == "String" then .string else .struct x

/-- The type and its member, when `t` is written as a member of a type with
arguments, `G[Int].c`: in a pattern that is a case. -/
def caseOfType? : Ty → Option (Ty × Name)
  | .struct s => match (s.splitOn "].").reverse with
    | c :: g :: gs => if c.contains ']' || c.contains '.' then none
        else some (.struct ("].".intercalate (g :: gs).reverse ++ "]"), c)
    | _ => none
  | _ => none

mutual
/-- Reads a pattern: `p as a`, or several with commas between them when
`commas` holds. The names in it are bound as `k` says. -/
def patternAs (commas : Bool) (k : BindingKind) (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "a pattern too deeply nested"
  | n + 1 => do
    let first ← asNames n (← patternOr k n)
    if commas && (← atSym ",") then pure (.call "$tuple" (first :: (← patternsAfter k n)))
    else pure first

/-- Reads the names after `as` that the pattern `p` takes. The rest of a list,
`*p`, takes none. -/
def asNames (fuel : Nat) (p : Expr) : P Expr :=
  match fuel with
  | 0 => fail "a pattern too long"
  | n + 1 => do
    if p matches .call "$star" _ then return p
    unless ← acceptKw "as" do return p
    let x ← bindingName
    asNames n (.call "$as" [p, .call BindingKind.plain.callee [.str x]])

/-- Reads the parts of a tuple after its first, where a comma may follow
the last. -/
def patternsAfter (k : BindingKind) (fuel : Nat) : P (List Expr) :=
  match fuel with
  | 0 => fail "a pattern too long"
  | n + 1 => do
    unless ← acceptSym "," do return []
    if (← peek).all endsPattern then return []
    let p ← asNames n (← patternOr k n)
    pure (p :: (← patternsAfter k n))

/-- Reads patterns that `|` separates. -/
def patternOr (k : BindingKind) (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "a pattern too deeply nested"
  | n + 1 => do
    if ← acceptSym "*" then return .call "$star" [← patternPart k n]
    let p ← patternPart k n
    if ← acceptSym "|" then pure (.call "$or" [p, ← patternOr k n]) else pure p

/-- Reads the patterns of a case, a struct or a list up to the symbol
`close`: each with the name of its field, `x=p`, or after `*`, if it has
one. -/
def patternArgs (k : BindingKind) (close : String) (fuel : Nat) : P (List Expr) :=
  match fuel with
  | 0 => fail "a pattern too long"
  | n + 1 => do
    if ← acceptSym close then return []
    let p ← if (← peek) matches some (.ident _) && (← peek2) == some (.sym "=") then do
        let x ← memberName
        expectSym "="
        fieldPattern x <$> patternAs false k n
      else patternAs false k n
    if ← acceptSym "," then pure (p :: (← patternArgs k close n))
    else
      expectSym close
      pure [p]

/-- Reads the values of the case `c` of the type `t`, if parentheses are
next. A case without them is another callee, as a `union` needs them. -/
def patternCase (k : BindingKind) (t : Ty) (c : Name) (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "a pattern too deeply nested"
  | n + 1 => do
    if ← acceptSym "(" then pure (.call "$case()" (.list t [] :: .str c :: (← patternArgs k ")" n)))
    else pure (.call "$case" [.list t [], .str c])

/-- Reads a pattern that no operator divides. -/
def patternPart (k : BindingKind) (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "a pattern too deeply nested"
  | n + 1 => do
    let start ← get
    match ← peek with
    | some (.ident "var") => let _ ← next; patternPart .var n
    | some (.ident "ref") => let _ ← next; patternPart .ref n
    | some (.sym "==") =>
      let _ ← next
      let e ← unaryExpr n
      if (← peek).all endsPattern then pure (.call "$equals" [e])
      else pure (.call "$value" [← exprAfter n e])
    | some (.sym "...") => let _ ← next; pure (.call "$value" [.place (.var "...")])
    | some (.sym ".") =>
      let _ ← next
      patternCase k .unknown (← memberName) n
    | some (.sym "(") =>
      let _ ← next
      if ← acceptSym ")" then return .call "$tuple" []
      let p ← patternAs true k n
      expectSym ")"
      pure p
    | some (.sym "[") => let _ ← next; .call "$elements" <$> patternArgs k "]" n
    | some (.sym "{") =>
      let _ ← next
      pure (.call "$struct" (.list .unknown [] :: (← patternArgs k "}" n)))
    | some (.ident x) =>
      if x == "True" || x == "False" || x == "None" || keywords.contains x then patternValue n
      else if (← peek2) == some (.sym "[") then
        -- `List[Int]` and `G[Int]` are types, and `xs[0]` a value.
        let t ← plainType n
        if let some (t, c) := caseOfType? t then patternCase k t c n
        else if ← acceptSym "." then patternCase k t (← memberName) n
        else if ← acceptSym "(" then pure (.call "$struct" (.list t [] :: (← patternArgs k ")" n)))
        else set start; patternValue n
      else
        let _ ← next
        if ← acceptSym "(" then
          pure (.call "$struct" (.list (patternType x) [] :: (← patternArgs k ")" n)))
        else if ← atSym "." then
          let some (.ident c) ← peek2 | fail "expected a name"
          let _ ← next
          let _ ← next
          if (← peek).all endsPattern then pure (.call "$member" [.place (.field (.var x) c)])
          else if ← atSym "(" then patternCase k (patternType x) c n
          else set start; patternValue n
        else if (← peek).all endsPattern then
          if keywords.contains x then fail "expected a pattern" else pure (namedPattern k x)
        else set start; patternValue n
    | _ => patternValue n

/-- Reads a pattern that is a value: a literal, or a member of members. Any
other expression is no pattern. -/
def patternValue (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "a pattern too deeply nested"
  | n + 1 => do
    let e ← unaryExpr n
    if (← peek).all endsPattern then
      match e with
      | .int _ | .num _ | .bool _ | .str _ | .unary .neg (.num _) => pure e
      | .place (.field ..) => pure (.call "$member" [e])
      | e => pure (.call "$value" [e])
    else
      let e ← exprAfter n e
      pure (.call "$value" [e])

/-- Reads the rest of an expression that starts with the operand `e`. -/
def exprAfter (fuel : Nat) (e : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    let (e, _) ← binaryLevels.foldrM (init := (e, [])) fun ops (e, tighter) => do
      pure (← arithRest n ops tighter e, ops :: tighter)
    let e ← match ← acceptOp compOps with
      | some op => pure (.binary op e (← arith n binaryLevels))
      | none => pure e
    orRest n (← andRest n e)
end

/-- The names that a pattern has bound so far, in the order of the text. -/
abbrev NameNumbers := StateM (List (BindingKind × Name))

mutual
/-- The pattern `p` with each name replaced by its number among the names
that it binds. In an alternative of `|`, `shared` holds the names of the one
before it with their numbers, which the same names take. -/
def numberNames (shared : List (Name × Nat)) : Expr → NameNumbers Expr
  | .call f [.str x] => do
    let some k := BindingKind.all.find? (·.callee == f) | return .call f [.str x]
    if let some i := shared.lookup x then return .call f [.int i]
    let names ← get
    set (names ++ [(k, x)])
    pure (.call f [.int names.length])
  | .call "$or" [p, q] => do
    let before := (← get).length
    let p ← numberNames shared p
    let own := ((← get).drop before).zipIdx.map fun ((_, x), i) => (x, before + i)
    pure (.call "$or" [p, ← numberNames (own ++ shared) q])
  | .call f ps => if f == "$equals" || f == "$value" then pure (.call f ps) else .call f <$> numberAll shared ps
  | p => pure p

/-- Numbers the names of each of the patterns `ps` (`numberNames`). -/
def numberAll (shared : List (Name × Nat)) : List Expr → NameNumbers (List Expr)
  | [] => pure []
  | p :: ps => do pure ((← numberNames shared p) :: (← numberAll shared ps))
end

/-- Reads a pattern, with a comma outside parentheses when `commas` holds,
and gives it with the statements that declare its names. -/
def pattern (commas : Bool) (fuel : Nat) : P (Expr × List Stmt) := do
  let p ← patternAs commas .plain fuel
  let (p, names) := (numberNames [] p).run []
  pure (p, names.zipIdx.map fun ((k, x), i) => bindName k x i)

end MojoGrimoire.Parse
