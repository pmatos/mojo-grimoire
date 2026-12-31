import MojoGrimoire.Parse.Constants

/-!
The parsing of assignments (#1600).

An assignment is a chain `P₁ = P₂ = … = e`, where each `=` may be `+=` or
another operator with `=`. Each `P` is a target: an expression that names a
place, a tuple of targets, or `var` or `ref` with what it declares. A target
may have a type, `P: T`. A chain is read from the right: `a = b = e` stores
`e` into `b`, and then the value of `b` into `a`, as `b = e` and `a = b` do.
So it stands for one statement for each target, the last first. A target
with an operator has the value `None` for the one before it, and so has an
element that a setter stores (`chainValue`). The value of `_` is `e` itself, moved, and
that of a tuple is none that can be used. The indices in the targets are
evaluated before `e`, the first target's first (`hoistIndices`).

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

/-- Whether the target of the link is a place with an element in it. -/
def ChainLink.hasElement (l : ChainLink) : Bool :=
  match l.target with
  | .value (.place p) => Parse.hasElement p
  | _ => false

/-- Whether the value `e` of an index can be kept in a variable: it is no form
that only a subscript reads, such as a slice or several indices. -/
def keepsIndex : Expr → Bool
  | .call f _ => !f.startsWith "$" && f != "slice" || f == condCall
  | _ => true

/-- The place `p` with each index that is no literal in a hidden variable, and
the statements that declare these. Each has a name of its own in the function,
since one block can hold several chains. -/
def hoistIndices : Place → P (Place × List Stmt)
  | .var x => pure (.var x, [])
  | .field p f => do let (p, ss) ← hoistIndices p; pure (.field p f, ss)
  | .transferred p => do let (p, ss) ← hoistIndices p; pure (.transferred p, ss)
  | .index p i => do
    let (p, ss) ← hoistIndices p
    if i matches .int _ | .str _ then return (.index p i, ss)
    unless keepsIndex i do fail "outside the subset: a computed index in a chain"
    let x := s!"$index{(← get).nextRef}"
    modify fun s => { s with nextRef := s.nextRef + 1 }
    pure (.index p (.place (.var x)), ss ++ [.decl x .unknown (some i)])
  | .deref x e =>
    if e matches .call "$operator" _ | .int _ then pure (.deref x e, []) else fail "outside the subset: a computed index in a chain"

/-- The variable that the place `p` lies in, `_` for the result of a call. -/
def targetRoot : Place → Name
  | .var x => x
  | .field p _ | .transferred p | .index p _ => targetRoot p
  | .deref .. => "_"

/-- The first name in the pattern `bound`. -/
def firstName : Expr → Name
  | .place p => targetRoot p
  | .call _ (p :: _) => firstName p
  | _ => "_"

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
  | .names kind (.call "$elements" ps), none => pure (elementStmts kind ps l.ty v)
  | .value (.call "$elements" ps), none | .value (.list .unknown ps), none =>
    pure (elementStmts .assign (← namedParts unpackDepth ps) l.ty v)
  | .names .ref (.place (.var "_")), none => pure [.discard v]
  | .names .ref (.place (.var x)), none =>
    -- A list written out lies nowhere before, so the name holds it as a variable does (#1594).
    if v matches .list .. then pure [.decl x l.ty (some v)] else
    pure [.refDecl x (if l.ty == .unknown then v else .call typedRefCall [.list l.ty [], v])]
  | .names kind (.call "$tuple" ps), none =>
    match starredName? (.call tupleCall ps) with
    | none => pure (unpackStmts kind ps (if kind == .ref then .unknown else l.ty) v)
    | some x =>
      -- The first name has no type when the value has another number of parts.
      let fits := match v with
        | .call "$tuple" es => es.length == ps.length
        | _ => true
      let first := firstName (.call tupleCall ps)
      pure [if fits || first.startsWith "*" then .discard (.call noOperator [.place (.var x)]) else .decl first .unknown none]
  | .names .var (.place (.var "_")), none =>
    pure [if l.ty == .unknown then .discard v else .decl "_" l.ty (some v)]
  | .names .var (.place (.var x)), none => pure [.decl x l.ty (some v)]
  | .names _ (.place p), none => pure (typeOnly l.ty ++ [.assign p v])
  -- With an operator the name has no value to start from.
  | .names _ (.place (.var x)), some op => pure [.decl x l.ty none, .expr (.call (augCallee op) [.place (.var x), v])]
  | .names _ (.place p), some op =>
    -- What is changed in place is found first, with a `var` before it or not.
    pure (typeOnly l.ty ++ [.expr (.call (augCallee op) [.place (latePlace p), v])])
  | .names .., _ => fail "expected `=` after a pattern"
  | .value (.call "$tuple" ps), none =>
    pure (unpackStmts .assign (← namedParts unpackDepth ps) l.ty v)
  | .value (.call "$tuple" ps), some op =>
    pure (typeOnly l.ty ++ [.expr (.call (augCallee op) [.place (← callPlace (.call tupleCall ps)), v])])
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
      -- An error of the value comes before that of a target that nothing can change.
      if p matches .deref _ (.int _) then return typeOnly l.ty ++ [.discard v, .assign p v]
      if l.ty != .unknown && takesContext v then
        pure [.decl typedName l.ty (some v), .assign p (.transfer (.var typedName))]
      else pure (typeOnly l.ty ++ [.assign p v])

/-- The statements that store the value `v` into the target of the link `l`,
and the value that the target has for the one before it in the chain, `outer`,
none when that is one nothing can use. A `ref` binds only what is itself bound
to a place. -/
def linkValue (stored : Bool) (l : ChainLink) (v : Expr) (outer : Target) : P (List Stmt × Option Expr) := do
  let bindsRef := outer matches .names .ref _
  let kept : Expr := .transfer (.var typedName)
  match l.target, l.op with
  | _, some _ => pure (← storeInto l v, some (.place (.var "None")))
  | .names .ref (.place (.var "_")), none => pure ([.refDecl typedName v], some (.place (.var typedName)))
  | .names .var (.place (.var "_")), none | .value (.place (.var "_")), none =>
    pure ([.decl typedName l.ty (some v)], some (if bindsRef then .int 0 else kept))
  | .names kind (.place (.var x)), none =>
    pure (← storeInto l v, some (if bindsRef && kind != .ref then .int 0 else .place (.var x)))
  | .value (.place p), none =>
    if !bindsRef && hasElement p && !(outer matches .value (.place _) | .names .var (.place _)) then
      fail "outside the subset: the value of an element in a chain"
    let value := if stored then Expr.call storedCall [.place p] else .place p
    pure (← storeInto l v, some (if bindsRef then .int 0 else value))
  | _, none => pure (← storeInto l v, none)

/-- Whether the target of the link is a list pattern. -/
def ChainLink.takesElements (l : ChainLink) : Bool :=
  l.op.isNone && (l.target matches .names _ (.call "$elements" _) | .value (.call "$elements" _) | .value (.list .unknown _))

/-- The statements that the chain of the targets `ls`, the last first,
stands for, with the value `v` for its last. The value of a list pattern is what
it takes apart. In a chain that has an element among its targets, `stored`, the value
of each place says that a chain gives it. -/
def chainStmts (stored : Bool) : List ChainLink → Expr → P (List Stmt)
  | [], _ => pure []
  | [l], v => storeInto l v
  | l :: k :: ls, v => do
    if l.takesElements then
      let ss ← storeInto l chainedValue
      return (if v == chainedValue then [] else [.decl chainedName .unknown (some v)]) ++ ss ++
        (← chainStmts stored (k :: ls) chainedValue)
    let (ss, value) ← linkValue stored l v k.target
    match value with
    | some v => pure (ss ++ (← chainStmts stored (k :: ls) v))
    | none => pure (ss ++ [.decl typedName .int none, .discard (.place (.var typedName))] ++ (← chainStmts stored (k :: ls) v))

/-- The targets `ls` of a chain, the last first, with their indices in
variables, and the statements that declare these in the order of the text. A
single target evaluates its own. -/
def chainIndices (ls : List ChainLink) : P (List ChainLink × List Stmt) := do
  if ls.length < 2 then return (ls, [])
  ls.reverse.foldlM (init := ([], [])) fun (done, ss) l => do
    let .value (.place p) := l.target | return (l :: done, ss)
    let (p, more) ← hoistIndices p
    return ({ l with target := .value (.place p) } :: done, ss ++ more)

/-- Whether the pattern `bound` binds the name `Self`. -/
def bindsSelf : Expr → Bool
  | .place (.var x) => x == "Self"
  | .call _ [] => false
  | .call f (p :: ps) => bindsSelf p || bindsSelf (.call f ps)
  | _ => false

/-- Reads the type of a variable, where a view names its origin as that of a
field does. One with the origin `_` has that of its first value. -/
def declaredView (n : Nat) : P Ty := do
  match ← insideHolder true (annotation n) with
  | .listIter t (.held .inferred .open) => pure (.listIter t (.view .inferred))
  | .listIter t (.held .changing .open) => pure (.listIter t (.view .changing))
  | .listIter t (.held .reading .open) => pure (.listIter t (.view .reading))
  | t => pure t

/-- Reads the names that a `var` or a `ref` declares, after it, with the
type of a `var` or of a `ref` of one name. -/
def namesTarget (kind : PatternKind) (n : Nat) : P ChainLink := do
  let bound ← targetPattern (fun t => [.sym "=", .sym ":", .sym ";", .newline].contains t) n
  let (kind, bound) := match bound with
    | .call "$var" [p] => (kind, p)
    | .call "$ref" [p] => (.ref, p)
    | p => (kind, p)
  -- `Self` names a type inside a struct, and nothing elsewhere: no variable has the name.
  if bindsSelf bound then
    return { target := .value (.place (.var "Self")), ty := ← if ← acceptSym ":" then annotation n else pure .unknown }
  if kind == .ref then
    let typed ← if bound matches .call "$tuple" _ then pure false else acceptSym ":"
    return { target := .names .ref bound, ty := ← if typed then annotation n else pure .unknown }
  if let (some x, .place _) := (starredName? bound, bound) then
    return { target := .value (.call noOperator [.place (.var x)]), ty := ← if ← acceptSym ":" then annotation n else pure .unknown }
  return { target := .names .var bound, ty := ← if ← acceptSym ":" then declaredView n else pure .unknown }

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
value: a name is declared with the type, so that a use of it finds no value, and those of a tuple with the types of its
elements, which must be one of as many, but those of a pattern in brackets are not
declared at all. What a name stands for as a type of a tuple is not known here. Without a
type its parts are read as values, as any other expression is (`lateTarget`). -/
def unboundStmts (t : Ty) : Nat → Expr → Option (List Stmt)
  | 0, _ => none
  | n + 1, p => match p with
    | .place (.var x) => some [.decl x t none]
    | .call "$tuple" ps =>
      let ts := writtenTypes t
      if ts.length == ps.length then (ps.zip ts).foldr (init := some []) fun (p, u) ss => do
        pure ((← unboundStmts u n p) ++ (← ss))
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
  | .names _ bound =>
    -- A view with no value to give it its origin has none.
    let t := match l.ty with
      | .listIter t (.view _) => if t == .struct "$text" then l.ty else .listIter t (.held .inferred .open)
      | t => t
    match unboundStmts t unpackDepth bound with
    | some [] => pure [exprStmt (.call tupleCall [])]
    | some ss => pure ss
    | none => fail "outside the subset: a named type of a pattern"
  | .value e =>
    if l.ty == .unknown then return [exprStmt e]
    match e with
    | .place p =>
      let st ← get
      let own := st.locals.take (st.locals.length - st.paramCount)
      let root := targetRoot p
      if root == "_" || own.contains root then
        pure (typeOnly l.ty ++ if hasElement p then [.expr (.call mutableCall [.place p])] else [])
      else if st.locals.contains root then pure (typeOnly l.ty ++ [.expr (.call mutableCall [.place p])])
      else pure (typeOnly l.ty ++ [.assign p (.place p)])
    | e => pure (typeOnly l.ty ++ [.assign (← callPlace e) (.int 0)])

/-- The link `l`, whose `=` was just read, with the place that a call finds in
the place of the call. Nothing is stored into a `lambda`, which is not read then: it is a
target as a literal is. -/
def ChainLink.placed (l : ChainLink) : P ChainLink :=
  match l.target with
  | .names .. | .value (.place _) | .value (.call "$tuple" _) | .value (.call "$elements" _)
  | .value (.list .unknown _) => pure l
  | .value (.call "$lambda" _) => do pure { l with target := .value (.place (← callPlace (.int 0))) }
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
    let (ls, ss) ← chainIndices ls
    pure (ss ++ (← chainStmts (ls.any (·.hasElement)) ls v))

end MojoGrimoire.Parse
