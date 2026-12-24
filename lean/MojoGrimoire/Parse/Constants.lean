import MojoGrimoire.Parse.Lines

/-!
The parsing of parameters in brackets, of the claims after `where`, of the
traits that a struct names in parentheses, and of constants (#1814, `MojoGrimoire.Core.CtSig`).

A declaration whose parameters are all names of types with their bounds,
`[T: K & L, U]`, is a generic function as `Program.generics` records it. Any
other has a signature of its own. After the `:` of a parameter, names joined
by `&` are kept as they are: whether `K` in `[n: K]` is a trait or the type
of a value depends on its declaration.

The value of a constant is an expression, or a type that is none, such as
`List[Int]` (`typeValue`). A constant with parameters in a block is outside
the subset.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the name of a trait, or a function type that is one. -/
def boundName (fuel : Nat) : P Name := do
  unless ← atKw "def" do return ← name
  match ← annotation fuel with
  | .struct k => pure k
  | _ => fail "expected a trait"

/-- Reads what follows the `:` of a parameter in brackets: names joined by
`&`, or a type that is no name. -/
def paramBound (fuel : Nat) : P (List Name × Ty) := do
  match (names fuel).run (← get) with
  | .ok (ks, st) =>
    let ends := [.sym ",", .sym "]", .sym "=", .ident "where"]
    if st.toks.head?.any (ends.contains ·.tok) then
      set st
      return (ks, .unknown)
  | .error _ => pure ()
  return ([], ← annotation fuel)
where
  /-- Reads names joined by `&`. -/
  names : Nat → P (List Name)
    | 0 => fail "a bound too long"
    | n + 1 => do
      let k ← boundName n
      if ← acceptSym "&" then pure (k :: (← names n)) else pure [k]

/-- Reads parameters in brackets after their `[`, up to their `]`. After `*`
they take their arguments by name only, and the ones before `//` only from
the arguments of the call. -/
def ctParams : Nat → CtKind → P (List CtParam)
  | 0, _ => fail "a parameter list too long"
  | n + 1, kind => do
    if ← acceptSym "]" then return []
    if ← acceptSym "//" then
      unless (← acceptSym ",") || (← atSym "]") do fail "expected `]`"
      return ← ctParams n kind
    if (← atSym "*") && (← peek2) == some (.sym ",") then
      let _ ← next
      let _ ← next
      return ← ctParams n .keyword
    let variadic ← acceptSym "*"
    let x ← name
    let (bounds, ty) ← if ← acceptSym ":" then paramBound n else pure ([], .unknown)
    let default ← if ← acceptSym "=" then
        match ← wholeArg (expr n) with
        | .ok e => pure (some e)
        | .error e => match ← wholeArg (annotation n) with
          | .ok t => pure (some (typeValue t))
          | .error _ => throw e
      else pure none
    let p : CtParam := { kind := if variadic then .variadic else kind, name := x, bounds, ty, default }
    let more ← acceptSym ","
    unless more || (← atSym "]") do fail "expected `]`"
    let inferred := more && (← atSym "//")
    let rest ← ctParams n (if variadic then .keyword else kind)
    return (if inferred then { p with kind := .inferred } else p) :: rest

/-- The parameters `ps` with those before the last one that is `inferred`
inferred too: they stand before one `//`. -/
def markInferred (ps : List CtParam) : List CtParam :=
  let last := (ps.zipIdx.filter fun (p, _) => p.kind == .inferred).getLast?
  match last with
  | some (_, k) => ps.zipIdx.map fun (p, i) => if i ≤ k then { p with kind := .inferred } else p
  | none => ps

/-- The type parameters that the parameters `ps` are, each with its bounds,
when they are nothing more. -/
def plainTypeParams? (ps : List CtParam) : Option (List (Name × List Name)) :=
  if ps.all fun p => p.kind == .either && p.ty == .unknown && p.default.isNone then
    some (ps.map fun p => (p.name, p.bounds))
  else none

/-- Reads the claims after `where`, if it is next. A text after `else` is for
the message of an error. -/
def ctClaims (fuel : Nat) : P (List Expr) := do
  unless ← acceptKw "where" do return []
  let c ← expr fuel
  if ← acceptKw "else" then let _ ← expr fuel
  return [c]

/-- A nonempty composition of traits joined by `&`. Parentheses group
another composition. Accumulate names in reverse order, including across
groups, so that each name is added once (#862). -/
def traitComposition : Nat → List Name → P (List Name)
  | 0, _ => fail "too many conformances"
  | n + 1, ns => do
    let names ← if ← atKw "def" then do pure ((← boundName n) :: ns)
      else if ← acceptSym "(" then do
        let group ← traitComposition n ns
        expectSym ")"
        pure group
      else pure ((← name) :: ns)
    if ← acceptSym "&" then traitComposition n names else pure names

/-- The conformances of a struct after its opening parenthesis. The outer
list may be empty or have a trailing comma. A comma separates compositions,
so it cannot stand for a missing operand of `&`. Those before `where c` hold
under the condition `c`, and `not K` is `K where False` (#1945). -/
def conformances : Nat → List Name → List (Name × Expr) → P (List Name × List (Name × Expr))
  | 0, _, _ => fail "too many conformances"
  | n + 1, ns, cs => do
    if ← acceptSym ")" then return (ns.reverse, cs)
    let denied ← acceptKw "not"
    let names := (← traitComposition n []).reverse
    let condition ← if denied then pure [.bool false] else ctClaims n
    if denied then
      if ← acceptKw "else" then let _ ← expr n
    let (ns, cs) := match condition with
      | c :: _ => (ns, cs ++ names.map (·, c))
      | [] => (names.reverse ++ ns, cs)
    if ← acceptSym "," then conformances n ns cs else
      expectSym ")"
      pure (ns.reverse, cs)

/-- Records the signature `sig` of the declaration `key`, if it has one. -/
def addSignature (key : Name) (sig : CtSig) : P Unit := do
  unless sig == {} do
    modify fun st => { st with signatures := st.signatures ++ [(key, sig)] }

/-- Reads the value of a constant: an expression, or a type that is none. -/
def constValue (fuel : Nat) : P Expr := do
  let st ← get
  let whole (s : PState) : Bool := s.toks.head?.all fun t => t.tok == .newline || t.tok == .sym ";"
  match (exprs fuel).run st with
  | .ok (e, st') => if whole st' then set st' else fail "expected the end of the line"
                    return e
  | .error e => match (annotation fuel).run st with
    | .ok (t, st') => if whole st' then set st'; return typeValue t else throw e
    | .error _ => throw e

/-- Reads the names of `comptime a, b = e` after the first, `x`, and gives
them all as one name. -/
def constNames : Nat → Name → P Name
  | 0, _ => fail "too many constants"
  | n + 1, x => do
    if ← acceptSym "," then constNames n (x ++ ", " ++ (← nonDiscardName)) else pure x

/-- Reads what follows the `:` of a constant: several names of traits joined by
`&`, or a type. -/
def constType (fuel : Nat) : P (List Name × Ty) := do
  match (paramBound.names fuel).run (← get) with
  | .ok (ks@(_ :: _ :: _), st) => do set st; pure (ks, .unknown)
  | _ => pure ([], ← annotation fuel)

/-- Reads a constant of the file, or of the struct or trait `owner`, after
its `comptime`, which stands after `before` other declarations or members,
and records it. A string literal alone on the line after it is its docstring,
and the end of that line is left. Where a value is `required`, as everywhere
but in a trait, one without is an error at its `:`. -/
def constDecl (owner : Option Name) (before fuel : Nat) (required := true) : P Unit := do
  let x ← constNames fuel (← nonDiscardName)
  let params ← if ← acceptSym "[" then do pure (markInferred (← ctParams fuel .either)) else pure []
  let line ← curLine
  let (bounds, ty) ← if ← acceptSym ":" then constType fuel else pure ([], .unknown)
  let value ← if ← acceptSym "=" then some <$> constValue fuel else pure none
  if required && value.isNone then throw ⟨line, "only traits may contain a comptime member without an initializer"⟩
  let c : CtConst := { owner, name := x, sig := { params }, ty, value, before, bounds }
  modify fun st => { st with constants := st.constants ++ [c] }
  if let (some .newline, some (.str _), some .newline) := (← peek, ← peek2, ← peek3) then
    let _ ← next
    let _ ← next

/-- Reads a constant in a block after its `comptime`. -/
def ctConstant (fuel : Nat) : P Stmt := do
  let x ← constNames fuel (← nonDiscardName)
  if ← atSym "[" then fail "outside the subset: a constant with parameters in a block"
  let ty ← if ← acceptSym ":" then annotation fuel else pure .unknown
  expectSym "="
  return .decl (constMark ++ x) ty (some (← constValue fuel))

/-- Reads the claim, and the message, of a `comptime assert` after its
keywords. -/
def ctAssert (fuel : Nat) : P Stmt := do
  let c ← expr fuel
  let m ← if ← acceptSym "," then do pure [← expr fuel] else pure []
  return .expr (.call ctAssertCall (c :: m))

end MojoGrimoire.Parse
