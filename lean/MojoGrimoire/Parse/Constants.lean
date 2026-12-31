import MojoGrimoire.Parse.Lines
import MojoGrimoire.Parse.PlainType
import MojoGrimoire.Check.IndexErrors
import MojoGrimoire.Parse.BracketParams
import MojoGrimoire.Parse.FunctionTypes

/-!
The parsing of parameters in brackets, of the claims after `where`, and of
constants (#1814, `MojoGrimoire.Core.CtSig`).

A declaration whose parameters are all names of types with their bounds,
`[T: K & L, U]`, is a generic function as `Program.generics` records it. Any
other has a signature of its own. After the `:` of a parameter, names joined
by `&` are kept as they are: whether `K` in `[n: K]` is a trait or the type
of a value depends on its declaration.

The value of a constant is an expression, or a type that is none, such as
`List[Int]` (`typeValue`). A constant with parameters in a block is kept
in its statement (`localFamily?`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the name of a trait, or a function type that is one. -/
def boundName (fuel : Nat) : P Name := boundNameOf (plainType fuel)

/-- Reads parameters in brackets after their `[`, up to their `]` (`readParams`). -/
def ctParams (n : Nat) (kind : CtKind) : P (List CtParam) :=
  readParams (expr n) (plainType n) (annotation n) n kind

/-- The type parameters that the parameters `ps` are, each with its bounds,
when they are nothing more. -/
def plainTypeParams? (ps : List CtParam) : Option (List (Name × List Name)) :=
  if ps.all fun p => p.kind == .either && p.ty == .unknown && p.default.isNone then
    some (ps.map fun p => (p.name, p.bounds))
  else none

/-- Reads the claims after each `where` that is next (`claimsOf`). -/
def ctClaims (n : Nat) : P (List Expr) := claimsOf (expr n) n

/-- Records the signature `sig` of the declaration `key`, if it has one. -/
def addSignature (key : Name) (sig : CtSig) : P Unit := do
  unless sig == {} do
    modify fun st => { st with signatures := st.signatures ++ [(key, sig)] }

/-- Reads the value of a constant: an expression, or a type that is none. -/
def constValue (fuel : Nat) : P Expr := do
  let st ← get
  let whole (s : PState) : Bool := s.toks.head?.all fun t => t.tok == .newline || t.tok == .sym ";"
  match (exprs fuel).run st with
  | .ok (e, st') =>
    if whole st' then set st' else fail notAtEnd
    -- The name of a generic type alone is another name for it, and no value.
    if let .call f [] := e then if let some g := openTypeValue? (.struct f) then return .place (.var g)
    return e
  | .error e => match (annotation fuel).run st with
    | .ok (t, st') => if whole st' then set st'; return typeValue t else throw e
    -- What starts with `def` is a function type, and the error is in that.
    | .error e' => throw (if st.toks.head?.any (·.tok == .ident "def") then e' else e)

/-- What stands before the `=` of a constant: a name, or several of these with
commas, in parentheses or not. -/
inductive ConstPattern where
  | name (x : Name)
  | tuple (ps : List ConstPattern)

/-- Reads the patterns of `comptime a, (b, _) = e`, and whether they form a tuple:
one alone does with a comma after it. Each `_` is a constant with a name of its own, which
the text that is printed for the program shows. -/
def constPatterns : Nat → P (List ConstPattern × Bool)
  | 0 => fail "too many constants"
  | n + 1 => do
    let p ← if ← acceptSym "(" then
        let (ps, tuple) ← constPatterns n
        expectSym ")"
        pure (match ps, tuple with
          | [p], false => p
          | ps, _ => .tuple ps)
      else if ← acceptKw "_" then pure (.name s!"_discard{(← get).toks.length}")
      else .name <$> nonDiscardName
    unless ← acceptSym "," do return ([p], false)
    if ← atSym ")" then return ([p], true)
    return (p :: (← constPatterns n).1, true)

/-- The name of the constant that the patterns `ps` of a tuple give, all of the names
at once (`constMeanings`), and the further constants with their values: a part that
is a tuple itself is one named with the number of its place
after `key`. -/
def constParts (key : Name) : Nat → List ConstPattern → Name × List (Name × Expr)
  | 0, _ => (key, [])
  | n + 1, ps =>
    let named := ps.zipIdx.map fun
      | (.name x, _) => (x, [])
      | (.tuple qs, i) =>
        let inner := s!"{key}_{i}"
        let (x, parts) := constParts inner n qs
        (inner, if x == inner then parts else (x, .place (.var inner)) :: parts)
    let parts := named.flatMap (·.2)
    match named with
    | [(x, _)] => (key, (x, .place (.index (.var key) (.int 0))) :: parts)
    | _ => (", ".intercalate (named.map (·.1)), parts)

/-- Reads the pattern of a constant after its `comptime`: the name that its value has
(`constParts`), the further constants, and whether it is one name alone, which
may have parameters and a type. -/
def constPattern (fuel : Nat) : P (Name × List (Name × Expr) × Bool) := do
  let plain := !((← atSym "(") || (← atKw "_"))
  let key := s!"_unpack{(← get).toks.length}"
  match ← constPatterns fuel with
  | ([.name x], false) => return (x, [], plain)
  | ([.tuple ps], false) | (ps, _) =>
    let (x, parts) := constParts key fuel ps
    return (x, parts, plain)

/-- Skips the docstring of a constant on the line where it ends, as in
`comptime N = 1 "a"`. -/
def lineDocstring : P Unit := do
  if (← peek) matches some (.str _) then
    let _ ← next

/-- Reads what follows the `:` of a constant: several names of traits joined by
`&`, or a type. -/
def constType (fuel : Nat) : P (List Name × Ty) := do
  match (paramBoundOf.names (plainType fuel) fuel).run (← get) with
  | .ok (ks@(_ :: _ :: _), st) => do set st; pure (ks, .unknown)
  | _ => pure ([], ← annotation fuel)

/-- Reads a constant of the file, or of the struct or trait `owner`, after
its `comptime`, which stands after `before` other declarations or members,
and records it. A string literal alone on the line after it is its docstring,
and the end of that line is left. Where a value is `required`, as everywhere
but in a trait, one without is an error at its `:`. -/
def constDecl (owner : Option Name) (before fuel : Nat) (required := true) : P Unit := do
  let (x, parts, plain) ← constPattern fuel
  unless plain do
    if owner.isSome then fail "'comptime' constants inside structs must be declared separately"
    unless ← atSym "=" do fail "expected '=' after comptime declaration"
  let params ← if ← acceptSym "[" then do pure (markInferred (← ctParams fuel .either)) else pure []
  let line ← curLine
  let (bounds, ty) ← if ← acceptSym ":" then constType fuel else pure ([], .unknown)
  let claims ← ctClaims fuel
  let value ← if ← acceptSym "=" then some <$> constValue fuel else pure none
  if required && value.isNone then throw ⟨line, "only traits may contain a comptime member without an initializer"⟩
  let c : CtConst := { owner, name := x, sig := { params, claims }, ty, value, before, bounds }
  unless ((← get).originNames.lookup x).isSome do
    let others := parts.map fun (y, e) => { c with name := y, value := some e }
    modify fun st => { st with constants := st.constants ++ c :: others }
  if let (some .newline, some (.str _), some .newline) := (← peek, ← peek2, ← peek3) then
    let _ ← next
    let _ ← next
  else lineDocstring

/-- Reads the rest of `comptime _[a: Int] = e` after the `_`, which is called `x`. No constant is
declared so, whatever stands in the brackets, and `a` is no name in `e`. An error of `e` comes first. -/
def discardSubscript (x : Name) (fuel : Nat) : P (List Stmt) := do
  let _ ← next
  let _ ← ctParams fuel .either
  unless ← acceptSym "=" do fail "expected '=' after comptime declaration"
  let value ← constValue fuel
  if value matches .int _ | .str _ | .bool _ then
    fail "invalid comptime declaration: expected an identifier or '_'"
  return [.decl (constMark ++ x) .unknown (some value), .discard (.place (.var x)), .decl "_" (Check.indexErrorType (.immutablePlace (.var "_"))) none]

/-- Reads a constant in a block after its `comptime`: one statement, and one more for
each part of a pattern that is a pattern itself. -/
def ctConstant (fuel : Nat) : P (List Stmt) := do
  let (x, parts, plain) ← constPattern fuel
  if x.startsWith "_discard" && (← atSym "[") then return ← discardSubscript x fuel
  unless plain || (← atSym "=") do fail "expected '=' after comptime declaration"
  let params ← if ← acceptSym "[" then do pure (markInferred (← ctParams fuel .either)) else pure []
  let ty ← if ← acceptSym ":" then annotation fuel else pure .unknown
  let claims ← ctClaims fuel
  expectSym "="
  let value ← constValue fuel
  lineDocstring
  if !params.isEmpty || !claims.isEmpty then
    let head : NestedHead := { name := x, brackets := params, claims, result := ty }
    return [.decl (constMark ++ x) .unknown (some (.call familyCall (value :: head.toExprs)))]
  return .decl (constMark ++ x) ty (some value) :: parts.map fun (y, e) => .decl (constMark ++ y) .unknown (some e)

/-- Reads the claim, and the message, of a `comptime assert` after its
keywords. -/
def ctAssert (fuel : Nat) : P Stmt := do
  let c ← expr fuel
  let m ← if ← acceptSym "," then do pure [← expr fuel] else pure []
  return .expr (.call ctAssertCall (c :: m))

/-- Reads a type that may stand in parentheses. A tuple is left to
`annotation`. -/
def bracketedType : Nat → P Ty
  | 0 => fail "a type too deeply nested"
  | n + 1 => do
    let start ← get
    if ← acceptSym "(" then
      unless ← atSym ")" do
        let t ← bracketedType n
        if ← acceptSym ")" then return t
      set start
    annotation n

/-- Reads what a handler catches, after `except`: a type, if it names one, and
the name that the error gets, if any. Before `:`, the type is the name of a
struct, in parentheses or not. Any other name is what the handler calls the
error, and then it has no parentheses. A type of another form needs `as`. -/
def handlerHead (fuel : Nat) : P (Option Ty × Option Name) := do
  let toks := (← get).toks
  let opened := (toks.takeWhile (·.tok == .sym "(")).length
  let ahead : List Tok := ((toks.drop opened).take (opened + 2)).map (·.tok)
  match ahead with
  | .sym ":" :: _ => if opened == 0 then return (none, none)
  | .ident "as" :: _ => if opened == 0 then let _ ← next; return (none, some (← declName))
  | .ident x :: rest =>
    if rest == List.replicate opened (.sym ")") ++ [.sym ":"] then
      unless opened == 0 || (← get).structs.contains x do fail "expected a name without parentheses"
      if (← get).structs.contains x then
        for _ in List.range opened do let _ ← next
        -- A generic type of the library stands here without its parameters.
        let t ← if ["Array", "List", "SIMD", "Span", "Tuple"].contains x then .struct <$> declName
          else annotation fuel
        for _ in List.range opened do let _ ← next
        return (some t, none)
      if x == "Self" then fail "expected a name"
      return (none, some (← declName))
  | _ => pure ()
  let t ← bracketedType fuel
  unless ← acceptKw "as" do fail "expected a name, or a type and `as`"
  return (some t, some (← declName))

/-- Reads the handlers of a `try`, whose bodies `block` reads. Each stands in the
second block of the one before. -/
def handlers (fuel : Nat) (block : P (List Stmt)) : P (List Stmt) := do
  let mut read : List (Option (Option Ty) × List Stmt) := []
  for _ in (← get).toks do
    unless ← acceptKw "except" do break
    let handled := (← get).lines
    let line ← curLine
    let (type, x) ← handlerHead fuel
    if type.isSome then markStmt
    let body ← match x with
      | some x => do
        markStmt
        let rest ← withLocals [x] block
        pure (.decl x .unknown (some (.call caughtCall [])) :: rest)
      | none => block
    -- A handler for the rest stands under a head of its own before others.
    let more ← atKw "except"
    if type.isNone && more then
      modify fun st => { st with
        lines := st.lines.take (st.lines.length - handled.length) ++ line :: handled }
    read := (if type.isSome || more then some type else none, body) :: read
  return read.foldl (init := []) fun later (head, body) => match head with
    | some type => [.ifElse (.call exceptCall ((type.map typeOperand).toList)) body later]
    | none => body

end MojoGrimoire.Parse
