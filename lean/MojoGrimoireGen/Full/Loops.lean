import MojoGrimoireGen.Full.Raising

/-!
The `for` loops of the generator over the whole subset (#1866), and the
statements that leave a loop.

A `for` runs over a range, whose bounds give it at most a few steps or are
the length of a list, or over a list: one that a place names, which it
borrows, or a list or an array of its own, a transfer, a copy, a call or a
literal, whose elements move into the loop. It binds each value by its name
alone, which cannot change; with `var`, as a variable of its own; or with
`ref`, as a reference to the element, whose assignment changes the list. A
pattern may take each tuple of two or more apart. While a loop borrows a list, its body
neither changes the length of the list nor moves it.

`break` and `continue` stand under an `if`, whose test reads a variable,
since nothing checks the dead code after one that always runs. A `continue`
in a `while` first counts the step. Before a `break`, the branch may also
move a variable from the loop around, which then holds no value after the
loop. No `finally` leaves a loop around it. In the body of a `try` with a
handler, nothing in such a branch raises: the model destroys too early what
the handler reads (`e_handler_value_used_break.mojo.held` in
`tests/sweep/finally/`).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoireGen

/-- The head of a `for`: how it binds a value, what it runs over, the
statements of its pattern when it has one, the variables that it binds, and
the list that it borrows, or the view and its lists. `pair?` is the name of a
pair of a dictionary, whose parts the statements bind. -/
structure Head where
  binding : LoopBinding
  source : Expr
  parts : List Stmt := []
  bound : List Var
  borrowed : List Name := []
  pair? : Option Name := none

/-- The name that a `for` binds: `_` one time in eight. -/
def loopName : GC Name := do
  if ← lift (chance 1 8) then pure "_" else lift (fresh "i")

/-- An `Int` from 0 to 3, or the length of a list: the number of steps of a
loop. -/
def steps (env : Env) : GC Expr := do
  if ← lift (chance 1 2) then return .int (← lift (between 0 4))
  if ← lift (chance 1 2) then if let some e ← lenOf env then return e
  match ← genE env .int 1 with
  | e@(.int _) => pure (.binary .mod (.place acc) (if e matches .int 0 then .int 3 else .int 4))
  | e => pure (.binary .mod e (.int 4))

/-- The head of a `for` over a range of `Int`s, or of another integer type
of the program. -/
def rangeHead (env : Env) : GC Head := do
  let ints := env.features.numbers.filter (·.isInt)
  let (t, source) ← if !ints.isEmpty && (← lift (chance 1 4)) then do
      let n := (← choose? ints).getD (.int .int)
      let a ← lift (below 3)
      let b ← lift (between a (a + 4))
      let lit (k : Nat) := convert n (.int k)
      pure (Ty.num n, if a == 0 then [lit b] else [lit a, lit b])
    else if ← lift (chance 1 2) then pure (.int, [← steps env])
    else if ← lift (chance 1 2) then do
      let a ← lift (below 7)
      pure (.int, [.int ((a : Int) - 3), .int ((a : Int) - 3 + (← lift (below 5)))])
    else do
      let d : Int := (← lift (between 1 3))
      let a : Int := (← lift (below 7))
      let n : Int := (← lift (below 4))
      let d := if ← lift (chance 1 2) then -d else d
      pure (.int, [.int a, .int (a + n * d), .int d])
  let binding ← lift (pick [LoopBinding.plain, .plain, .plain, .var] .plain)
  let x ← loopName
  let v : Var := { name := x, ty := t, mutable := binding == .var, depth := (← get).depth + 1 }
  pure { binding, source := .call "range" source, bound := if x == "_" then [] else [v] }

/-- The value of a list or an array that a `for` owns, and the type of its
elements. -/
def ownedSource (env : Env) : GC (Option (Expr × Ty)) := do
  let elems := [Ty.int] ++ env.scalars ++ env.elems ++ env.elems
  let some u ← choose? elems | pure none
  let t := Ty.list u
  let e? ← firstOf [transferOf env t, transferOf env t, copyOf env t, callOf env t 1, do
    let n ← lift (between 1 3)
    let es ← (List.range n).mapM fun _ => genE env u 1
    pure (some (.list .unknown es))]
  pure (e?.map (·, u))

/-- The head of a `for` over a list: one in a variable, borrowed, or a value
of its own. -/
def listHead (env : Env) : GC (Option Head) := do
  let c ← get
  let depth := c.depth + 1
  -- A borrowed list's elements must be of a type that can be copied.
  let lists := c.vars.filter fun v => readable c v && (rowTy? v.ty).any fun u => env.copying (.list u) != .none
  let borrowed ← if ← lift (chance 2 3) then choose? lists else pure none
  let (source, u, list?) ← match borrowed with
    | some v => do
      for x in v.name :: v.roots do markBusy x
      let whole ← if env.features.views then lift (chance 2 3) else pure true
      let source ← if whole then pure (Expr.place (.var v.name)) else Prod.fst <$> sliceOf v
      pure (source, (rowTy? v.ty).getD .int, some v)
    | none => do
      let some (e, u) ← ownedSource env | return none
      pure (e, u, none)
  -- A `var` copies the element of a borrowed list.
  let bindings := [LoopBinding.plain, .plain, .plain] ++
    (if list?.isNone || env.copying u == .implicit then [.var, .var] else []) ++
    (if list?.any (alterable c) then [.ref, .ref, .ref, .ref] else [])
  let binding ← lift (pick bindings .plain)
  let roots := (list?.map fun v => v.name :: v.roots).getD []
  -- The names of a pattern are read-only without `var`.
  let bind (x : Name) (t : Ty) (part : Bool := false) : Var :=
    let own := binding == .var
    let element := binding == .ref && !part
    { name := x, ty := t, depth, mutable := own || element, pinned := !own, element,
      roots := if own then [] else roots }
  let borrowed := (list?.map fun v => v.name :: v.roots).getD []
  if let some ts := elemTys? u then
    if ts.length > 1 && (← lift (chance 1 2)) then
      let names ← ts.mapM fun _ => loopName
      let kind : PatternKind := if binding == .var then .var else .ref
      let parts := unpackInto kind unpackDepth unpackName (names.map (.place ∘ .var))
      let bound := ((names.zip ts).filter (·.1 != "_")).map fun (x, t) => bind x t true
      return some { binding, source, parts, bound, borrowed }
  let x ← loopName
  pure (some { binding, source, bound := if x == "_" then [] else [bind x u], borrowed })

/-- The head of a `for` over `reversed(…)`, `enumerate(…)` or `zip(…)`, which
give the elements of a list that they borrow. -/
def iteratorHead (env : Env) : GC (Option Head) := do
  let some w ← iteratorWalk env | pure none
  let own ← lift (chance 1 3)
  let (binding, depth) := (if own then LoopBinding.var else .plain, (← get).depth + 1)
  let bind (x : Name) (t : Ty) : Var :=
    { name := x, ty := t, depth, mutable := own, pinned := !own, roots := if own then [] else w.borrowed }
  if let some ts := elemTys? w.ty then
    if ts.length > 1 && (← lift (chance 3 4)) then
      let names ← ts.mapM fun _ => loopName
      let parts := unpackInto (if own then .var else .ref) unpackDepth unpackName (names.map (.place ∘ .var))
      let bound := ((names.zip ts).filter (·.1 != "_")).map fun (x, t) => bind x t
      return some { binding, source := w.source, parts, bound, borrowed := w.borrowed }
  let x ← loopName
  pure (some { binding, source := w.source, bound := if x == "_" then [] else [bind x w.ty], borrowed := w.borrowed })

/-- The head of a `for` over the keys, the values or the pairs of a
dictionary, which it borrows. -/
def dictHead (env : Env) : GC (Option Head) := do
  let c ← get
  let some (v, k, u) ← choose? (dictsOf c) | pure none
  let (m, borrowed, depth) := (Place.var v.name, v.name :: v.roots, c.depth + 1)
  let read (x : Name) (t : Ty) : Var := { name := x, ty := t, depth, mutable := false, pinned := true, roots := borrowed }
  let kind ← lift (below 5)
  if kind < 2 then
    let (i, x, y) ← lift do pure (← fresh "i", ← fresh "r", ← fresh "r")
    let parts : List Stmt := [.refDecl x (.place (.field (.var i) "key")), .refDecl y (.place (.field (.var i) "value"))]
    return some { binding := .plain, source := .method m "items" [], parts, bound := [read x k, read y u], borrowed, pair? := some i }
  let (t, source) ← if kind < 4 then pure (u, Expr.method m "values" [])
    else lift (pick [(k, .place m), (k, .method m "keys" [])] (k, .place m))
  let binding ← lift (pick ([LoopBinding.plain, .plain] ++ (if env.copying t == .implicit then [.var] else []) ++
    if kind < 4 && storable c v then [.ref, .ref] else []) .plain)
  let x ← loopName
  let bound : Var := match binding with
    | .var => { name := x, ty := t, depth }
    | .ref => { read x t with mutable := true, element := true }
    | _ => read x t
  pure (some { binding, source, bound := if x == "_" then [] else [bound], borrowed })

/-- `var xs: List[T] = […]` for a `for` to run over, when the program has
lists and none is in scope. -/
def listFor (env : Env) (sh : Shape) : GC (List Stmt) := do
  if !env.features.lists || (← get).vars.any (isList ·.ty) then return []
  newStatement
  let u ← lift (pick (.int :: env.scalars ++ env.elems ++ env.elems) .int)
  let n ← lift (between 1 3)
  let es ← (List.range n).mapM fun _ => genE env u (min sh.exprDepth 1)
  let xs ← declareFresh "xs" (.list u) true n
  pure [.decl xs (.list u) (some (.list .unknown es))]

/-- The head of a `for`. -/
def forHead (env : Env) : GC Head := do
  newStatement
  let paired ← if env.features.dicts && (← lift (chance 3 4)) then attempt (dictHead env) else pure none
  if let some head := paired then
    newStatement
    return head
  let iterated ← if env.features.library && (← lift (chance 1 3)) then attempt (iteratorHead env) else pure none
  if let some head := iterated then
    newStatement
    return head
  let head ← if env.features.lists && (← lift (chance 3 4)) then
      match ← attempt (listHead env) with
      | some h => pure h
      | none => rangeHead env
    else rangeHead env
  newStatement
  pure head

/-- The `for` of the head `h` with the body `body`. -/
def Head.loop (h : Head) (body : List Stmt) : Stmt :=
  let x := if let some x := h.pair? then x else if h.parts.isEmpty then ((h.bound.head?.map (·.name)).getD "_") else unpackName
  .whileLoop (.call h.binding.header [h.source]) (.decl x .unknown none :: h.parts ++ body)

/-- The variables `pre` after a loop that began with them, whose body ends
as `post` and each of whose `break`s leaves it as one of `breaks`: those
that a `break` moves hold no value, and those that the loop stores into a
part of are marked. -/
def afterLoop (pre post : List Var) (breaks : List (List Var)) : List Var :=
  pre.map fun v =>
    let ends := (post :: breaks).filterMap (·.find? (·.name == v.name))
    let init := v.init && breaks.all fun b => (b.find? (·.name == v.name)).all (·.init)
    { v with init, stored := v.stored || ends.any (·.stored), moved := v.moved || ends.any (·.moved),
             reset := v.reset || ends.any (·.reset) }

/-- `if c:` with at most two statements and a `break` or a `continue`, in a
loop that it may leave, after the statements that go before a `continue`. -/
def exitStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  let some step := (← get).next? | simpleStmt env sh
  let c ← testOf env sh (always := true)
  let saved ← get
  let breaks ← lift (chance 1 2)
  modify fun c => { c with leaving := breaks, raises := c.raises && !c.caught }
  let ss ← (List.range (← lift (below 3))).mapM fun _ => simpleStmt env sh
  let post := (← get).vars
  if breaks then modify fun c => { c with breaks := post :: c.breaks }
  modify fun c => { c with leaving := saved.leaving, raises := saved.raises, vars := (restrict saved.vars post).zip saved.vars |>.map fun (v, p) =>
    { v with init := p.init, minLen := p.minLen, pinned := p.pinned, frozen := p.frozen } }
  newStatement
  let last := if breaks then [Stmt.loopExit .breakLoop] else step ++ [.loopExit .continueLoop]
  pure [.ifElse c (ss.flatten ++ last) []]

end MojoGrimoireGen.Full
