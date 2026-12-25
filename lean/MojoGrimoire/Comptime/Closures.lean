import MojoGrimoire.Comptime.CaptureList
import MojoGrimoire.Comptime.NestedDecorators
import MojoGrimoire.Comptime.Parameters

/-!
Functions inside functions as declarations of the program (#937).

A plain one is a function under a name of its own, which sees no variable of
the function around it. A closure is a struct with a field for each variable
that it captures by `var`, and a method `__call__`. Each variable that it
refers to is a parameter of that method, which every call passes, and so is
each that a closure among its captures refers to
(`tests/sweep/closures/README.md`, points 3 to 7).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name that stands for the type of `x` in the declaration of a
closure. -/
def typeName (x : Name) : Name := "type__of__" ++ x

/-- The name of the parameter for the variable `x`: the receiver of the method
around a closure is not that of the closure. -/
def paramFor (x : Name) : Name := if x == "self" then "self__c" else x

/-- A number that no other declaration inside a function has. -/
def nextNumber : M Nat := modifyGet fun st => (st.fresh, { st with fresh := st.fresh + 1 })

/-- The names in scope in a function inside the one around `sc`, where `own`
says what its own ones stand for. -/
def innerNames (sc : Scope) (own : List (Name × Meaning)) : List (Name × Meaning) :=
  own ++ ("self", .uncaptured) :: sc.names.map fun (x, m) => (x, if m.isVariable then .uncaptured else m)

/-- The function `fd` as a free one that holds copies of its statements: its
receiver has a value there. -/
def asFree (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p => if p.name != "self" then p else
      { p with conv := match p.conv with
          | .out => .mutable
          | .deinit => .owned
          | c => c } }

/-- Puts a copy of the function around `sc` before it, with the statements that
stand before the current one there, and `last` after them. -/
def addHeadCopy (sc : Scope) (last : List Stmt) : M Unit := do
  let name := s!"before__c{← nextNumber}"
  modify fun st => { st with
    headCopies := name :: st.headCopies
    out := { st.out with
      funs := st.out.funs ++ [{ asFree sc.within with name, body := sc.wrap last }]
      order := st.out.order ++ [.func st.out.funs.length] } }
  turnInMethod name

/-- Runs `x`, which gives a declaration inside the function around `sc`. In the
pass that checks every declaration, it and what checks it come before that
function, after a copy of the statements that stand before it there. -/
def inOrder {α : Type} (sc : Scope) (x : M (α × Decl)) : M α := do
  let st ← get
  if !st.checking then return (← x).1
  addHeadCopy sc stubBody
  modify fun st => { st with extra := [] }
  let (a, d) ← x
  declareChecks
  modify fun st' => { st' with
    extra := st.extra, own := st.own, out := { st'.out with order := st'.out.order ++ [d] } }
  pure a

/-- The parameters in brackets of the declaration `key` with the head `h`, with the values
that stand for them in the pass that checks every declaration, and what its
claims tell. -/
def checkedParams (r : Reader) (sc : Scope) (key : Name) (h : NestedHead) (names : List (Name × Meaning)) :
    M (List (Name × Meaning) × List Claim) := do
  let sig : CtSig := { params := h.brackets, claims := h.claims }
  if sig == {} then return ([], sc.facts)
  let params ← unknownParams r key sig names
  let facts ← declaredClaims r key sig params names sc.facts h.params
  modify fun st => { st with own := params.map (·.1) }
  pure (params ++ calledNames sig params, facts)

/-- Adds what the head `h` says beside its types, its decorators included, to the
program as written, for the declaration with the names `sig` and `defaults` there. -/
def addHead (h : NestedHead) (sig defaults : Name) (markers : Markers) : M Unit :=
  modify fun st => { st with source := { st.source with
    signatures := if h.brackets.isEmpty && h.claims.isEmpty then st.source.signatures else
      (sig, { params := h.brackets, claims := h.claims }) :: st.source.signatures
    defaults := if h.defaults.isEmpty then st.source.defaults else st.source.defaults ++ [(defaults, h.defaults)]
    markers := if markers == {} then st.source.markers else st.source.markers ++ [(defaults, markers)]
    decorators := if h.decorators.isEmpty then st.source.decorators else
      st.source.decorators ++ [(defaults, h.decorators)] } }

/-- The body `e` of a `lambda` as statements, and the type of its result, which
the head may give. `fd` is the function that it makes, in the scope `names`,
where the closures that it uses refer to `refs`. -/
def lambdaBody (r : Reader) (names : List (Name × Meaning)) (refs : List (Name × List Place)) (fd : FunDecl)
    (e : Expr) : M (Ty × List Stmt) := do
  if let .call "$set" [.place p, e] := e then return (.noneType, [.assign p e])
  if fd.result != .unknown then
    return (fd.result, [if fd.result == .noneType then .expr e else .ret (some e)])
  let st ← get
  let own ← stub r names { fd with result := .noneType }
  modify fun st => { st with refs, kept := [] }
  let sc : Scope := { names := bodyNames own names, within := { own with body := [] } }
  let t ← typeOf sc (← r.expr sc e)
  set st
  match t with
  | none | some .noneType => pure (.noneType, [.expr e])
  | some t => pure (settledTy t, [.ret (some e)])

/-- Declares the plain function with the head `h` inside the function around
`sc`. Its body is `body`, or the expression of a `lambda`. Gives its name in
the program. -/
def declarePlain (r : Reader) (sc : Scope) (h : NestedHead) (body : List Stmt ⊕ Expr) : M Name := do
  let block := sc.names.take (sc.names.length - sc.around)
  let named := body matches .inl _
  let earlier ← match if named then block.lookup h.name else none with
    | some (.nested g) => pure (some g)
    | some _ => reject sc (.duplicate h.name)
    | none => pure none
  let g := earlier.getD (← nameInFile sc s!"{h.name}__c{← nextNumber}")
  -- Only another function of its name may be called by it.
  let names := innerNames sc (if named && earlier.isNone then [(h.name, .uncaptured)] else [])
  let fd : FunDecl := ⟨g, h.params, h.result, [], h.places, h.raises⟩
  let (names, fd) ← match body with
    | .inl body => pure (names, { fd with body })
    | .inr e => do
      let (t, body) ← lambdaBody r names [] fd e
      pure ((typeName "result", .type t) :: names, { fd with result := .struct (typeName "result"), body })
  if named then onlyOnce r sc names fd h.name (h.brackets.map (·.name)) false
  let st ← get
  let i := st.source.funs.length
  let k := st.source.funs.countP (·.name == g)
  modify fun st => { st with
    envs := (g, { names }) :: st.envs, source := Program.indexed { st.source with funs := st.source.funs ++ [fd] } }
  addHead h (signatureKey none g k) (overloadName g k) h.markers
  if !st.checking then return g
  inOrder sc do
    let (params, facts) ← checkedParams r sc (signatureKey none g k) h names
    let x ← requestFun r i params
    let funs := (← get).out.funs
    let j := funs.length - 1 - funs.reverse.findIdx (·.name == x)
    readTask r { slot := .func j, source := fd, names := bodyNames fd (params ++ names), facts }
    modify fun st => { st with nestedFuns := x :: st.nestedFuns }
    pure (g, .func j)

/-- A variable that a closure refers to, itself or through a closure that it
captures: the parameter that takes it, and its place in the function around
the closure, also where a `ref` name in it stands for another (`target`). -/
structure Taken where
  param : Name
  conv : Conv
  ty : Ty
  place : Place
  target : Place

/-- Adds the variable `t` to those that a closure takes, once for each place,
and gives the name of its parameter. -/
def addTaken (ts : List Taken) (t : Taken) : List Taken × Name :=
  match ts.find? (·.target == t.target) with
  | some old =>
    (ts.map fun u => if u.param == old.param && t.conv == .mutable then { u with conv := .mutable } else u, old.param)
  | none => (ts ++ [t], t.param)

/-- What a closure with the captures `cs` takes at each call, and for each
closure among them, where what this one refers to stands in the body. When
`apart` holds, what the closures among them change is taken once more beside
what `cs` names, which `imm` lets the body only read. -/
def takenBy (sc : Scope) (cs : List Captured) (apart : Bool := false) : M (List Taken × List (Name × List Place)) := do
  let target := referredPlace (sc.wrap []) 100
  let mut ts : List Taken := []
  for c in cs do
    if c.way.refers then
      let conv : Conv := if c.way == .mut then .mutable else .ref
      ts := (addTaken ts { param := paramFor c.name, conv, ty := c.ty, place := c.place, target := target c.place }).1
  let mut inner : List (Name × List Place) := []
  let st ← get
  for d in (← cs.flatMapM (closuresOf ·.ty)).eraseDups do
    let some places := st.refs.lookup d | outside "a closure whose variables are not known where another captures it"
    let mut ps : List Place := []
    for ((x, conv, ty), place) in ((st.closures.lookup d).getD []).zip places do
      let t : Taken := { param := s!"{baseOf x}__of{ts.length}", conv, ty, place, target := target place }
      let (ts', y) := if apart && conv == .mutable then (ts ++ [t], t.param) else addTaken ts t
      ts := ts'
      ps := ps ++ [.var y]
    inner := inner ++ [(d, ps)]
  pure (ts, inner)
where
  /-- The name of the variable that the parameter `x` takes. -/
  baseOf (x : Name) : Name := (x.splitOn "__").headD x

/-- The initializer of the closure `c` with the captures `cs`. What it copies is
its own when `owned` holds, and dies here, the last one first. -/
def closureInit (c : Name) (cs : List Captured) (owned : Bool) : FunDecl :=
  let own := cs.filter (!·.way.refers)
  let copies := own.filter (·.way == .copy)
  let field (v : Captured) : Stmt :=
    let x := Place.var (paramFor v.name)
    .assign (.field (.var "self") v.name) (if v.way == .copy then .place x else .transfer x)
  { name := "__init__", result := .noneType
    params := ⟨.out, "self", .struct c⟩ :: own.map fun v =>
      ⟨if v.way == .copy && !owned then .read else .owned, paramFor v.name, .struct (typeName (paramFor v.name))⟩
    body := if own.isEmpty then [.pass] else
      own.map field ++ (if owned then copies.reverse.map fun v => .discard (.place (.var (paramFor v.name))) else []) }

/-- Declares the closure with the head `h` and the captures `cs` inside the
function around `sc`, as a struct, and gives its name. Its initializer owns
what it copies when `owned` holds. From here on, the
state tells where the variables stand that it refers to. -/
def declareClosure (r : Reader) (sc : Scope) (h : NestedHead) (body : List Stmt ⊕ Expr) (cs : List Captured)
    (owned : Bool) : M Name := do
  let named := body matches .inl _
  let c ← nameInFile sc s!"{closureStart}{← nextNumber}"
  let key := c ++ ".__call__"
  if let some x := cs.find? fun v => h.params.any (·.name == v.name) then reject sc (.duplicate x.name)
  let prog := (← get).out
  if let some x := (h.origin.getD []).find? fun x => cs.any fun v =>
      v.name == x && v.way == .mut && isTrivial prog v.ty then
    outside s!"a closure whose result is a reference to `{x}`, of a type that is used by value"
  let (taken, inner) ← takenBy sc cs
  let target := referredPlace (sc.wrap []) 100
  let own (taken : List Taken) := cs.map fun v => (v.name, Meaning.held <|
    if v.way.refers then .var (((taken.find? (·.target == target v.place)).map (·.param)).getD v.name)
    else .field (.var "self") v.name)
  let types := cs.map (fun v => (typeName (paramFor v.name), Meaning.type v.ty)) ++
    taken.map fun t => (typeName t.param, Meaning.type t.ty)
  let names := innerNames sc (own taken ++ (if named then [(h.name, .uncaptured)] else []) ++ types)
  let hidden := taken.map fun t => (⟨t.conv, t.param, .struct (typeName t.param)⟩ : Param)
  let call : FunDecl :=
    ⟨"__call__", ⟨.read, "self", .struct c⟩ :: h.params ++ hidden, h.result, [], h.places, h.raises⟩
  let kept := cs.filter (!·.way.refers)
  let out := (← get).out
  let trivial := cs.all (isTrivial out ·.ty)
  let copying : Copying := if kept.all (madeImplicitly out ·.ty) then .implicit
    else if kept.all (conformsTo out ·.ty "Copyable") then .explicit else .none
  let sd (call : FunDecl) : StructDecl :=
    { name := c, fields := kept.map fun v => (v.name, .struct (typeName (paramFor v.name)))
      copying
      fieldwiseInit := false, init := some (closureInit c cs owned), deinit := none, methods := [call]
      registerPassable := trivial
      conformances := if trivial then [trivialTrait] else match copying with
        | .implicit => ["ImplicitlyCopyable"]
        | .explicit => ["Copyable"]
        | .none => [] }
  modify fun st => { st with
    closures := (c, taken.map fun t => (t.param, t.conv, t.ty)) :: st.closures
    passes := (key, taken.zipIdx.map fun (t, index) => { param := t.param, closure := c, index }) :: st.passes
    source := Program.indexed { st.source with structs := st.source.structs ++ [sd call] } }
  let (names, call) ← match body with
    | .inl body => pure (names, { call with body })
    | .inr e => do
      -- The types of its parameters come first, and need no value of it.
      let (t, body) ← lambdaBody r (names ++ [("Self", .type (.struct c))]) inner call e
      pure ((typeName "result", .type t) :: names, { call with result := .struct (typeName "result"), body })
  let shift (n : Option Nat) := n.map (· + 1)
  let star := shift h.markers.star <|> if hidden.isEmpty then none else some (1 + h.params.length)
  addHead h (signatureKey (some c) "__call__" 0) key { slash := shift h.markers.slash, star }
  modify fun st => { st with
    envs := (c, { names, refs := inner }) :: st.envs, made := c :: st.made
    source := Program.indexed { st.source with structs := st.source.structs.map fun s => if s.name == c then sd call else s } }
  let c ← inOrder sc do
    let c ← requestStruct r c []
    if !(← get).checking then return (c, .func 0)
    let i := (← get).out.structs.findIdx (·.name == c)
    let all := names ++ [("Self", Meaning.type (.struct c))]
    let init := closureInit c cs owned
    readTask r { slot := .init i, source := init, names := bodyNames init all }
    let sig : CtSig := { params := h.brackets, claims := h.claims }
    let (params, facts) ← checkedParams r sc key h all
    let m ← if sig == {} then pure "__call__" else requestMethod r c 0 params
    let some done := (← get).out.structs[i]? | outside "a closure with no struct"
    readTask r { slot := .method i (done.methods.findIdx (·.name == m)), source := call
                 names := bodyNames call (params ++ all), facts, refs := inner }
    let some done := (← get).out.structs[i]? | outside "a closure with no struct"
    -- The methods of structs are checked after the functions, but this body
    -- where it stands.
    if let some body := done.methods.find? (·.name == m) then
      let name := c ++ ".body"
      modify fun st => { st with
        headCopies := name :: st.headCopies
        out := { st.out with
          funs := st.out.funs ++ [{ asFree body with name }], order := st.out.order ++ [.func st.out.funs.length]
          decorators := st.out.decorators ++ bodyDecorators st.out c m name } }
      turnInMethod name
      -- A variable that this body may only read, and a closure in it changes.
      if cs.any fun v => v.way == .imm && taken.any fun t => t.target == target v.place && t.conv == .mutable then
        let (apart, refs) ← takenBy sc cs true
        let params' := (asFree body).params.take (1 + h.params.length) ++ apart.map fun t => ⟨t.conv, t.param, t.ty⟩
        let j := (← get).out.funs.length - 1
        modify fun st => { st with out := { st.out with
          funs := st.out.funs.modify j fun fd => { fd with params := params' } } }
        let source := { call with params := params' }
        readTask r { slot := .func j, source, facts, refs, names := bodyNames source (own apart ++ params ++ all) }
    pure (c, .struct i done.defaultMembers)
  modify fun st => { st with refs := (c, taken.map (·.place)) :: st.refs }
  pure c

/-- The variables that the closure `c` refers to, as statements that use
them. -/
def usesFor (sc : Scope) (c : Name) : M (List Stmt) := do
  pure (usesAt sc (((← get).refs.lookup c).getD []))

/-- Declares a function that makes the closure `c` with the captures `cs` for
nothing, since no statement uses it: it dies there before what was passed for
the copies. Gives its name in the program. -/
def declareUnused (r : Reader) (c : Name) (cs : List Captured) : M Name := do
  let g := s!"{unusedMark}{← nextNumber}"
  let own := cs.filter (!·.way.refers)
  let x (v : Captured) : Place := .var (paramFor v.name)
  let fd : FunDecl :=
    { name := g, result := .noneType
      params := own.map fun v => ⟨.owned, paramFor v.name, .struct (typeName (paramFor v.name))⟩
      body := .decl "$closure" .unknown (some (.call c (own.map fun v =>
          if v.way == .copy then .place (x v) else .transfer (x v)))) ::
        (own.filter (·.way == .copy)).reverse.map fun v => .discard (.place (x v)) }
  let names := (← envOf c).names
  let i := (← get).source.funs.length
  modify fun st => { st with
    envs := (g, { names }) :: st.envs, source := Program.indexed { st.source with funs := st.source.funs ++ [fd] } }
  requestFun r i []

/-- Whether the place `p` is the variable of a loop over a range. -/
def loopOf (sc : Scope) (p : Place) : Bool :=
  match p with
  | .var x => (bindingOf x 1000 (sc.wrap [])).any fun (_, _, range) => range
  | _ => false

/-- The result of reading a statement: what stands for it, the scope after
it, and whether a path goes on after it. -/
structure Read where
  out : List Stmt
  scope : Scope
  goesOn : Bool := true

/-- The statements that make the closure of the `def` in a block with the head
`h`, whose capture list is `list`, and the body `body`. -/
def makeClosure (r : Reader) (sc : Scope) (h : NestedHead) (list : List Capture) (body : List Stmt) :
    M Read := do
  let block := sc.names.take (sc.names.length - sc.around)
  if (block.lookup h.name).isSome then reject sc (.duplicate h.name)
  let cs ← capturedBy sc list (blockUses (h.name :: h.params.map (·.name)) body)
  onlyOnce r sc (innerNames sc []) ⟨h.name, h.params, h.result, [], h.places, h.raises⟩ h.name (h.brackets.map (·.name)) true
  -- The variable of a loop over numbers is the loop's: a closure changes a copy.
  let counters := (cs.filter fun v => v.way == .mut && (loopOf sc v.place)).map (·.name)
  let n ← nextNumber
  let cs := cs.map fun v => if counters.contains v.name then { v with place := .var s!"{v.name}__m{n}" } else v
  let copies := counters.map fun x => Stmt.decl s!"{x}__m{n}" .unknown (some (.place (.var x)))
  let sc := copies.foldl Scope.after { sc with
    names := counters.map (fun x => (x, .held (.var s!"{x}__m{n}"))) ++ sc.names }
  let later := blockUses [] (sc.next.filter (· != .expr (.place (.var h.name))))
  let used := (← get).checking || later.contains h.name || cs.all (·.way.refers)
  let c ← declareClosure r sc h (.inl body) cs used
  let args := (cs.filter (!·.way.refers)).map fun v =>
    if v.way == .copy then Expr.place v.place else .transfer v.place
  let uses ← usesFor sc c
  let done (out : List Stmt) (sc' : Scope) : Read := { out := copies ++ out, scope := out.foldl Scope.after sc' }
  if used then return done (.decl h.name .unknown (some (.call c args)) :: uses) (sc.dynamics [h.name])
  let g ← declareUnused r c cs
  pure (done (.expr (.call g (args ++ (← hiddenArgs g))) :: uses) sc)

end MojoGrimoire.Comptime
