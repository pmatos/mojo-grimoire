import MojoGrimoire.Parse.Constants

/-!
The parsing of assignments (#1600).

An assignment is a chain `P₁ = P₂ = … = e`, where each `=` may be `+=` or
another operator with `=`. Each `P` is a target: an expression that names a
place, a tuple of targets, or `var` or `ref` with what it declares. A target
may have a type, `P: T`. A chain is read from the right: `a = b = e` stores
`e` into `b`, and then the value of `b` into `a`, as `b = e` and `a = b` do.
So it stands for one statement for each target, the last first. A target
with an operator has the value `None` for the one before it.

The type of a declaration is that of its variable. The type of a place that
exists must be a type, and `x: T = e` stands for `_: T` and `x = e`: `x`
keeps its own type, to which `e` converts. Only a value whose parts take
their type from where it stands, a literal in brackets, a tuple or a
conditional, is a `T` first. With no value, `x: T` stands for `_: T` alone.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the place `p` has an element in it, whose index a program
computes. -/
def hasElement : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => hasElement p
  | .index .. => true
  | .deref .. => true

/-- What an `=` of a chain stores into: the names that `var` or `ref`
declares, or what the expression `e` names. -/
inductive Target where
  | names (kind : PatternKind) (bound : Expr)
  | value (e : Expr)

/-- One target of a chain, with the type written after it, `unknown` when
there is none, and the operator before the `=` after it. -/
structure ChainLink where
  target : Target
  ty : Ty := .unknown
  op : Option BinOp := none

/-- Whether evaluating an index of the place `p` early or late makes no
difference: each is a literal. -/
def fixedIndices : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => fixedIndices p
  | .index p (.int _) => fixedIndices p
  | .index .. | .deref .. => false

/-- The variable that the place `p` lies in, `_` for the result of a call. -/
def targetRoot : Place → Name
  | .var x => x
  | .field p _ | .transferred p | .index p _ => targetRoot p
  | .deref .. => "_"

/-- The statement that evaluates to the type `t` and does nothing else. -/
def typeOnly (t : Ty) : List Stmt := if t == .unknown then [] else [.decl "_" t none]

/-- The hidden variable that holds a value whose form takes its type from
where it stands, between the type written after a place and the place. -/
def typedName : Name := "$typed"

/-- Whether the value `e` takes the type of its parts from where it stands:
a literal in brackets or braces, a tuple, a conditional, or a member of the
type that is expected, such as `.red` (#1810). -/
def takesContext : Expr → Bool
  | .list .. => true
  | .call f _ => [tupleCall, condCall, dictCall, setCall, namedBraces, caseOfExpected true, caseOfExpected false].contains f
  | _ => false

/-- The statements that store the value `v` into the target of the link
`l`. -/
def storeInto (l : ChainLink) (v : Expr) : P (List Stmt) := do
  match l.target, l.op with
  | .names .ref (.call "$tuple" ps), none => pure (unpackStmts .ref ps .unknown v)
  | .names kind (.call "$elements" ps), none => pure (elementStmts kind ps l.ty v)
  | .value (.call "$elements" ps), none | .value (.list .unknown ps), none =>
    pure (elementStmts .assign (← namedParts unpackDepth ps) l.ty v)
  | .names .ref (.place (.var "_")), none => pure [.discard v]
  | .names .ref (.place (.var x)), none =>
    pure [.refDecl x (if l.ty == .unknown then v else .call typedRefCall [.list l.ty [], v])]
  | .names .var (.call "$tuple" ps), none => pure (unpackStmts .var ps l.ty v)
  | .names .var (.place (.var "_")), none =>
    pure [if l.ty == .unknown then .discard v else .decl "_" l.ty (some v)]
  | .names .var (.place (.var x)), none => pure [.decl x l.ty (some v)]
  | .names _ (.place p), none => pure (typeOnly l.ty ++ [.assign p v])
  | .names _ (.place (.var x)), some _ => pure [.decl x .unknown none]
  | .names _ (.place p), some op =>
    -- What is changed in place is found first, with a `var` before it or not.
    pure (typeOnly l.ty ++ [.expr (.call (augCallee op) [.place (latePlace p), v])])
  | .names .., _ => fail "expected `=` after a pattern"
  | .value (.call "$tuple" ps), none =>
    pure (unpackStmts .assign (← namedParts unpackDepth ps) l.ty v)
  | .value (.call "$tuple" ps), some op =>
    -- A tuple has no such operator, whether it is written in place or not.
    pure (typeOnly l.ty ++ [.expr (.binary op (.call tupleCall ps) v)])
  | .value (.call "$elements" ps), some op | .value (.list .unknown ps), some op =>
    -- A list literal is a new value, which nothing changes in place.
    pure (typeOnly l.ty ++ [.expr (.call (augCallee op) [.place (← callPlace (.list .unknown ps)), v])])
  | .value (.place (.var "_")), none =>
    pure [if l.ty == .unknown then .discard v else .decl "_" l.ty (some v)]
  | .value e, op =>
    let .place p := e | fail "expected a place"
    match op with
    | some op => pure (typeOnly l.ty ++ [.expr (.call (augCallee op) [.place p, v])])
    | none =>
      if l.ty != .unknown && takesContext v then
        pure [.decl typedName l.ty (some v), .assign p (.transfer (.var typedName))]
      else pure (typeOnly l.ty ++ [.assign p v])

/-- The value that the target of the link `l` has for the target before it
in a chain. A `ref` binds only what is itself bound to a place, `outer`
says. -/
def linkValue (l : ChainLink) (outer : Target) : P Expr := do
  if l.op.isSome then return .place (.var "None")
  match l.target with
  | .names kind (.place (.var x)) =>
    if x == "_" then fail "outside the subset: the value of `_` in a chain"
    if (outer matches .names .ref _) && kind != .ref then
      fail "a `ref` to the value of an assignment"
    pure (.place (.var x))
  | .value (.place p) =>
    if p == .var "_" then fail "outside the subset: the value of `_` in a chain"
    if outer matches .names .ref _ then fail "a `ref` to the value of an assignment"
    if hasElement p then fail "outside the subset: the value of an element in a chain"
    pure (.place p)
  | _ => fail "outside the subset: the value of a pattern in a chain"

/-- Whether the target of the link is a list pattern. -/
def ChainLink.takesElements (l : ChainLink) : Bool :=
  l.op.isNone && (l.target matches .names _ (.call "$elements" _) | .value (.call "$elements" _) | .value (.list .unknown _))

/-- The statements that the chain of the targets `ls`, the last first,
stands for, with the value `v` for its last. A target before the last is
evaluated before the value and stored into after it, so an index in it must
be a literal. The value of a list pattern is what it takes apart. -/
def chainStmts : List ChainLink → Expr → P (List Stmt)
  | [], _ => pure []
  | [l], v => storeInto l v
  | l :: k :: ls, v => do
    if let .value (.place p) := k.target then
      unless fixedIndices p do fail "outside the subset: a computed index in a chain"
    if l.takesElements then
      let ss ← storeInto l chainedValue
      return (if v == chainedValue then [] else [.decl chainedName .unknown (some v)]) ++ ss ++
        (← chainStmts (k :: ls) chainedValue)
    let ss ← storeInto l v
    pure (ss ++ (← chainStmts (k :: ls) (← linkValue l k.target)))

/-- Reads the names that a `var` or a `ref` declares, after it, with the
type of a `var` or of a `ref` of one name. -/
def namesTarget (kind : PatternKind) (n : Nat) : P ChainLink := do
  let bound ← targetPattern (fun t => t == .sym "=" || t == .sym ":") n
  let bound := match bound with
    | .call "$var" [p] => p
    | p => p
  if kind == .ref then
    let typed ← if bound matches .call "$tuple" _ then pure false else acceptSym ":"
    return { target := .names .ref bound, ty := ← if typed then annotation n else pure .unknown }
  return { target := .names .var bound, ty := ← if ← acceptSym ":" then annotation n else pure .unknown }

/-- Reads a target of a chain, or its value. -/
def target (n : Nat) : P ChainLink := do
  if ← acceptKw "var" then namesTarget .var n
  else if ← acceptKw "ref" then namesTarget .ref n
  else if ← startsElements then
    let e ← targetPattern (fun t => t == .sym "=" || t == .sym ":") n (placed := pure)
    return { target := .value e, ty := ← if ← acceptSym ":" then annotation n else pure .unknown }
  else
    let e ← exprs n
    return { target := .value e, ty := ← if ← acceptSym ":" then annotation n else pure .unknown }

/-- The parts `ps` of a pattern that no `=` follows as the values that they are
read as: a list literal where the pattern is one in brackets. -/
def partValues : Nat → List Expr → List Expr
  | 0, _ => []
  | n + 1, ps => ps.map fun
    | .call "$tuple" qs => .call tupleCall (partValues n qs)
    | .call "$elements" qs => .list .unknown (partValues n qs)
    | .call "$star" [p] => (partValues n [p]).headD p
    | .place (.deref _ e) => lateValue e
    | p => p

/-- The types of the elements of the tuple type `t`, as a program writes it. -/
def writtenTypes : Ty → List Ty
  | .fn ps g _ => if appliedGeneric? g == some "Tuple" then ps.types else []
  | _ => []

/-- What `var` or `ref` before the pattern `p` stands for with the type `t` and no
value: a name is declared with the type, and those of a tuple with the types of its
elements, which must be one of as many, but those of a pattern in brackets are not
declared at all. What a name stands for as a type of a tuple is not known here. Without a
type its parts are read as values, as any other expression is (`lateTarget`). -/
def unboundStmts (kind : PatternKind) (t : Ty) : Nat → Expr → Option (List Stmt)
  | 0, _ => none
  | n + 1, p => match p with
    | .place (.var x) =>
      if kind == .var then some [.decl x t none] else if t == .unknown then none else some (typeOnly t)
    | .call "$tuple" ps =>
      let ts := writtenTypes t
      if ts.length == ps.length then (ps.zip ts).foldr (init := some []) fun (p, u) ss => do
        pure ((← unboundStmts .var u n p) ++ (← ss))
      else if t matches .struct _ then none
      else if t != .unknown && ts.isEmpty then some [.decl "_" .noneType (some (.int 0))]
      else some (ps.filterMap fun
        | .place (.var x) => some (.decl x .unknown none)
        | .place (.deref _ e) => some (.expr e)
        | _ => none)
    | .call "$elements" _ =>
      some (if t != .unknown then typeOnly t else [.expr (.call lateTarget (partValues n [p]))])
    | .place (.deref _ e) => some (typeOnly t ++ [.expr e])
    | .place p => some (typeOnly t ++ [.expr (.place p)])
    | _ => none

/-- The statements of the target `l` that no `=` follows, a declaration or
a type alone, or an expression. The variable of a type alone must be one
that the function declares: whether another can be stored into, only its
declaration says. -/
def lastTarget (l : ChainLink) : P (List Stmt) := do
  match l.target with
  | .names kind bound => match unboundStmts kind l.ty unpackDepth bound with
    | some [] => pure [exprStmt (.call tupleCall [])]
    | some ss => pure ss
    | none => fail (if l.ty matches .struct _ then "outside the subset: a named type of a pattern" else "expected `=` after a pattern")
  | .value e =>
    if l.ty == .unknown then return [exprStmt e]
    match e with
    | .place p =>
      let st ← get
      let own := st.locals.take (st.locals.length - st.paramCount)
      let root := targetRoot p
      if root == "_" || own.contains root then
        if hasElement p then fail "outside the subset: a type after an element"
        pure (typeOnly l.ty)
      else if st.locals.contains root then fail "outside the subset: a type after a parameter"
      else pure (typeOnly l.ty ++ [.assign p (.place p)])
    | e => pure (typeOnly l.ty ++ [.assign (← callPlace e) (.int 0)])

/-- The link `l`, whose `=` was just read, with the place that a call finds in
the place of the call. -/
def ChainLink.placed (l : ChainLink) : P ChainLink :=
  match l.target with
  | .names .. | .value (.place _) | .value (.call "$tuple" _) | .value (.call "$elements" _)
  | .value (.list .unknown _) => pure l
  | .value e => do pure { l with target := .value (.place (← callPlace (unnamedBraces e))) }

/-- Reads a declaration, an assignment or an expression statement, after
the targets `ls` of its chain, the last first. -/
def assignment : Nat → List ChainLink → P (List Stmt)
  | 0, _ => fail "a chain too long"
  | n + 1, ls => do
    let l ← target n
    if ← acceptSym "=" then return ← assignment n ((← l.placed) :: ls)
    if let some op ← acceptOp augOps then return ← assignment n ({ ← l.placed with op } :: ls)
    if ls.isEmpty then return ← lastTarget l
    let .value v := l.target | fail "expected `=` after a pattern"
    unless l.ty == .unknown do fail "expected `=` after a type"
    chainStmts ls v

end MojoGrimoire.Parse
