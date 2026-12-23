import MojoGrimoireGen.Full.Value
import MojoGrimoire.Parse.Unpacking

/-!
The statements of the generator over the whole subset (#501): those of the
scalar fragment over every type, and field and element assignments,
`append`, calls and setters as statements, `_ =` discards, and `ref`
bindings to a place or to a call that returns a reference, and folds of a
value into the checksum.

A `while` restores the state that its variables had before it: the loop
may run no iteration, and its body moves only variables declared in it, so
a later iteration never reads a value an earlier one moved. A list
declared outside a loop is never replaced whole inside it, so that the
length it is known to have only grows. An `if` joins its two blocks: a
variable that one block moves has no value after it, which makes moves on
one branch only, and the reinitialization that may follow, part of what
the generator writes.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoireGen

/-- The shape of a function body: the most levels an expression nests, the
most statements a block holds, and the most blocks a statement nests. -/
structure Shape where
  exprDepth : Nat := 2
  blockLength : Nat := 4
  nesting : Nat := 2
  /-- Whether the checksum's values are printed as they are folded in. -/
  verbose : Bool := false
  deriving Repr

/-- The types a variable may have: `Int`, `Bool`, and, as the features
allow, the program's other number types, the structs, the tuple types,
`List[Int]`, a list of another scalar, and lists of structs and tuples. -/
def varTypes (env : Env) : List Ty :=
  let numbers := env.features.numbers.map .num
  [.int, .int, .bool] ++ numbers ++ (if env.features.structs then (env.structs.filter (!·.archetype)).map (.struct ·.name) else []) ++
    env.tuples ++
    (if env.features.lists then [.list .int] ++ (numbers.take 1 ++ env.elems).map .list else [])

/-- Declares a fresh variable of type `t`, which holds a value or not, in
the innermost loop. -/
def declareFresh (pfx : String) (t : Ty) (init : Bool) (minLen : Nat := 0) : GC Name := do
  let x ← lift (fresh pfx)
  declare { name := x, ty := t, init, depth := (← get).depth, minLen }
  pure x

/-- A `print` of a part of the variable `v`: a number or a `Bool`, or else a
tuple of these, or the length of a list. -/
def printPart (env : Env) (v : Var) : List Stmt :=
  if isList v.ty then [.print [.call "len" [.place (.var v.name)]]] else
  match (paths env v).find? (isScalar ·.2) <|> (paths env v).find? (printable ·.2) with
  | some (p, _) => [.print [.place p]]
  | none => []

/-- The function that `e` calls, if its value has parts. -/
def wholeCall? (env : Env) (e : Expr) : Option FInfo :=
  let find (f : Name) := env.funs.find? fun fi => fi.name == f && showsEnd fi.result
  match e with
  | .call f _ | .callValue _ (.place (.index (.var f) _)) _ => find f
  | _ => none

/-- What follows a statement that gives the variable `x` the value of `e`:
a `print` of a part of `x` when `e` is a call of a function. When such a
value is never read, the model destroys it after the temporaries of the
call (`u_call_temp` in `tests/sweep/destruction/`), and gets stuck when the
call raises (`a_unread_result` in `tests/sweep/raising/`). -/
def readResult (env : Env) (x : Name) (e : Expr) : GC (List Stmt) := do
  let some v := (← get).var? x | pure []
  pure (if (wholeCall? env e).isSome then printPart env v else [])

/-- `var x: T = e`, or `var x = e`, which inference types; a list is
declared with a literal of a few elements, whose number it then has. -/
def declStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  let t ← lift (pick (varTypes env) .int)
  match t with
  | .list u => do
    if ← lift (chance 2 3) then
      let n ← lift (below 4)
      let es ← (List.range n).mapM fun _ => genE env u sh.exprDepth
      let x ← declareFresh "xs" t true n
      pure [.decl x t (some (.list .unknown es))]
    else
      let e ← genE env t sh.exprDepth
      let x ← declareFresh "xs" t true
      pure (.decl x t (some e) :: (← readResult env x e))
  | _ => do
    -- The type of a number is written where a bare literal takes it.
    if let .num n := t then
      if t != .int && (← lift (chance 1 4)) then
        let e ← lift (numberLit n)
        return [.decl (← declareFresh "v" t true) t (some e)]
    if let some ts := elemTys? t then
      if ts.all isScalar && (← lift (chance 1 4)) then
        let es ← ts.mapM fun et => match et with
          | .num n => lift (numberLit n)
          | _ => do pure (.bool (← lift (chance 1 2)))
        return [.decl (← declareFresh "v" t true) t (some (tupleLit es))]
    let e ← genE env t sh.exprDepth
    let annot ← if ← lift (chance 2 3) then pure t else pure .unknown
    let x ← declareFresh "v" t true
    pure (.decl x annot (some e) :: (← readResult env x e))

/-- `x = e` for a variable of type `t` that may be replaced whole: locked
first, with the list that it refers into, so that `e` does not read it. -/
def assignVar (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let targets := c.vars.filter fun v => replaceable v && lockable c v &&
    (!isList v.ty || v.depth == c.depth)
  let some v ← choose? targets | pure none
  markPassed v
  let e ← genE env v.ty sh.exprDepth
  modifyVar v.name fun w => { w with init := true, minLen := 0, reset := true }
  pure (some (.assign (.var v.name) e :: (← readResult env v.name e)))

/-- Whether the compiler may crash on an assignment to the place `p` of type
`t`: a tuple in a field of a field, when the outer field is assigned later
(`docs/conformance/compiler-bugs/issue-1592-nested-tuple.json`). -/
def crashes (p : Place) (t : Ty) : Bool := match p with
  | .field (.field ..) _ => (elemTys? t).isSome
  | _ => false

/-- `p.f = e`, `p.f.g = e` or `xs[k] = e` for a place whose root may
change, locked first. No part of a `kept` variable that has parts itself is
replaced, no part on which the compiler may crash, and none is given the
value of a call that may raise, as for `readResult`. -/
def assignPart (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let fields := c.vars.flatMap fun v =>
    if v.mutable && !v.counter && !v.frozen && !gone c v && readable c v && lockable c v then
      ((paths env v).drop 1).filterMap fun (p, t) =>
        if v.kept && hasParts t || crashes p t then none else some (p, t, v)
    else []
  let elements := c.vars.filterMap fun v => match v.ty with
    | .list u => if v.mutable && !v.frozen && !gone c v && readable c v && lockable c v && v.minLen > 0 &&
        !(v.kept && hasParts u) then
        some (Place.index (.var v.name) (.int 0), u, v) else none
    | _ => none
  let some (p, t, v) ← choose? (fields ++ elements) | pure none
  let p ← match p with
    | .index b@(.var _) _ => do
      if isList v.ty then pure (Place.index b (.int (← lift (below v.minLen)))) else pure p
    | p => pure p
  markLocked v.name
  if !isList v.ty || p matches .field .. then modifyVar v.name fun w => { w with stored := true }
  let e ← genE env t sh.exprDepth
  pure (if (wholeCall? env e).any (·.raises) then none else some [.assign p e])

/-- `xs.append(e)`, after which `xs` has one more element. -/
def appendStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let some v ← choose? (c.vars.filter fun v => isList v.ty && v.mutable && !v.frozen &&
    readable c v && lockable c v) | pure none
  let .list u := v.ty | pure none
  markLocked v.name
  let e ← genE env u sh.exprDepth
  modifyVar v.name fun w => { w with minLen := w.minLen + 1 }
  pure (some [.expr (.method (.var v.name) "append" [e])])

/-- A setter `p.s(e)` of a struct place whose root may change, as a
statement. -/
def setterStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  if !env.features.methods then return none
  let c ← get
  let options := env.structs.flatMap fun si =>
    (si.setters ++ if c.raises then si.puts else []).flatMap fun (m, _, t) =>
    (mutablePlaces env c (.struct si.name)).map fun (p, v) => (p, v, m, t)
  let some (p, v, m, t) ← choose? options | pure none
  markLocked v.name
  pure (some [.expr (.method p m [← genE env t sh.exprDepth])])

/-- A getter or a setter that may raise, as a statement, where its error has
somewhere to go. -/
def raisingStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  if !c.raises then return none
  let puts := env.structs.flatMap fun si => si.puts.flatMap fun (m, _, t) =>
    (mutablePlaces env c (.struct si.name)).map fun (p, v) => (p, v, m, some t)
  let checks := env.structs.flatMap fun si => si.checks.flatMap fun (m, _, _) =>
    (readablePlaces env c (.struct si.name)).map fun (p, v) => (p, v, m, none)
  let some (p, v, m, arg) ← choose? (puts ++ checks) | pure none
  match arg with
  | some t => do
    markLocked v.name
    pure (some [.expr (.method p m [← genE env t sh.exprDepth])])
  | none => pure (some [.discard (.method p m [])])

/-- A call as a statement: of a function that returns nothing, or `_ =` of
one that returns a value. A call that returns a reference and borrows two
variables with parts is left out, since the model may end these in the
wrong order (`u_discard_ref` in `tests/sweep/destruction/`). -/
def callStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  if !env.features.calls then return none
  let some fi ← choose? (callable env (← get)) | pure none
  let args ← fi.params.mapM fun p => genArg env p sh.exprDepth
  let some args := args.mapM id | pure none
  let c ← get
  let borrowed := args.filterMap fun
    | .place p => (c.var? (Place.root p)).bind fun v => if showsEnd v.ty then some v.name else none
    | _ => none
  if fi.origin.isSome && borrowed.eraseDups.length > 1 then return none
  let call ← callExpr fi args
  pure (some [if fi.result == .noneType then .expr call else .discard call])

/-- `ref r = p` for a struct place, or `ref r = f(…)` for a function that
returns a reference: `r` and the root it refers into are pinned. -/
def refStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  if !env.features.refs then return none
  let c ← get
  let refFuns := (callable env c).filter (·.origin.isSome)
  if !refFuns.isEmpty && (← lift (chance 1 2)) then
    let some fi ← choose? refFuns | pure none
    let args ← fi.params.mapM fun p => genArg env p sh.exprDepth
    let some args := args.mapM id | pure none
    let roots := args.filterMap fun | .place q => some (Place.root q) | _ => none
    for x in roots do modifyVar x fun v => { v with pinned := true, frozen := true }
    let c' ← get
    let mutable := roots.all fun x => (c'.var? x).any (·.mutable)
    let r ← lift (fresh "r")
    let roots := roots.flatMap fun x => x :: ((c'.var? x).map (·.roots)).getD []
    declare { name := r, ty := fi.result, mutable, pinned := true, depth := c.depth, roots }
    pure (some [.refDecl r (← callExpr fi args)])
  else
    let options := c.vars.flatMap fun v =>
      if readable c v && !v.counter then
        (paths env v).filterMap fun (p, t) => match t with
          | .struct _ => some (p, t, v)
          | _ => none
      else []
    let some (p, t, v) ← choose? options | pure none
    modifyVar v.name fun w => { w with pinned := true, frozen := true }
    let r ← lift (fresh "r")
    declare { name := r, ty := t, mutable := v.mutable, pinned := true, depth := c.depth,
              roots := v.name :: v.roots }
    pure (some [.refDecl r (.place p)])

/-- A method that a struct or type parameter has from a trait, called as a
statement: one that changes its receiver, or `_ =` of one that gives a
value. -/
def traitStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  if ← lift (chance 1 4) then
    let some e ← traitCallOf env (← lift (pick (.int :: env.scalars) .int)) sh.exprDepth | return none
    return some [.discard e]
  let options := env.structs.flatMap fun si =>
    (si.methods.filter fun m => m.receiver == .mutable && (!m.raises || c.raises)).flatMap fun m =>
      (mutablePlaces env c (.struct si.name)).map fun (p, v) => (p, v, m)
  let some (p, v, m) ← choose? options | pure none
  markPassed v
  pure (some [.expr (.method p m.name [← genE env m.arg sh.exprDepth])])

/-- `var v = e` or `v = e` for a value `e` of a type parameter that the
body may own. -/
def archetypeStmt (env : Env) : GC (Option (List Stmt)) := do
  let some si ← choose? (env.structs.filter fun si => si.archetype && si.owned) | pure none
  let t := Ty.struct si.name
  if ← lift (chance 1 3) then
    let c ← get
    let some v ← choose? (c.vars.filter fun v => v.ty == t && v.mutable && !v.pinned && !v.frozen &&
      lockable c v) | pure none
    markLocked v.name
    let some e ← archetypeOf env t | pure none
    modifyVar v.name fun w => { w with init := true }
    pure (some [.assign (.var v.name) e])
  else
    let some e ← archetypeOf env t | pure none
    let v ← lift (fresh "v")
    declare { name := v, ty := t, kept := true, depth := (← get).depth }
    pure (some [.decl v (if ← lift (chance 1 2) then t else .unknown) (some e)])

/-- Folds a number or a `Bool` in a place that the statement may read into the
checksum (`MojoGrimoireGen.Checksum`). -/
def foldStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let places := env.scalars.flatMap fun t =>
    (readablePlaces env c t).map fun (p, v) => (p, v, t)
  let some (p, v, t) ← choose? places | pure none
  markBusy v.name
  pure (some (fold sh.verbose (.place p) t))

/-- `a, b = b, a` for two variables of one type that is copied implicitly
and that the statement may both replace. -/
def swapStmt (env : Env) : GC (Option (List Stmt)) := do
  let c ← get
  let vs := c.vars.filter fun v => readable c v && lockable c v && replaceable v &&
    env.copying v.ty == .implicit
  let some v ← choose? vs | pure none
  let some w ← choose? (vs.filter fun w => w.ty == v.ty && w.name != v.name) | pure none
  let (a, b) := (Expr.place (.var v.name), Expr.place (.var w.name))
  pure (some (unpackStmts .assign [a, b] .unknown (tupleLit [b, a])))

/-- `var a, b = e` for a tuple type that the program uses, or `a, b = e` for
variables that the statement may replace, locked first, so that `e` does
not read them. When `e` is a place, its elements are copied, so each must
be copied implicitly. A literal that a pattern takes apart may hold places
alone. A `var` pattern may name an element `_`. -/
def unpackStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let some t ← choose? env.tuples | pure none
  let ts := (elemTys? t).getD []
  let value : GC Expr := do
    if ← lift (chance 1 4) then
      if let some e ← implicitOf env t then return e
    if ← lift (chance 1 3) then
      return tupleLit (← ts.mapM fun et => genE env et (sh.exprDepth - 1))
    -- A borrowed copy or transfer aside, any value of the type.
    match ← genE env t sh.exprDepth with
    | .place p => if env.copying t == .implicit then pure (.place p) else pure (.copy p)
    | e => pure e
  if ← lift (chance 1 3) then
    let mut names : List Name := []
    for et in ts do
      let c ← get
      let some v ← choose? (c.vars.filter fun v => v.ty == et && replaceable v && lockable c v) | return none
      markLocked v.name
      names := names ++ [v.name]
    let e ← value
    for x in names do modifyVar x fun w => { w with init := true, reset := true }
    pure (some (unpackStmts .assign (names.map (.place ∘ .var)) .unknown e))
  else
    let e ← value
    -- The model gets stuck when a call raises and no part of its result is read.
    let read := (wholeCall? env e).any (·.raises)
    let names ← ts.mapM fun et => do
      if !read && (← lift (chance 1 8)) then pure "_" else declareFresh "v" et true
    let c ← get
    let reads := if read then (names.filterMap c.var?).flatMap (printPart env) else []
    pure (some (unpackStmts .var (names.map (.place ∘ .var)) .unknown e ++ reads))

/-- The test of an `if`: a `Bool` expression. One that reads no variable
gives way to a test of the checksum when `always` holds, or when the
program has number types besides `Int`: the compiler decides a test of
constants of these before it runs, and takes the branch it skips for dead
code, which the model does only for `Int` and `Bool` (`u_const_if_typed` in
`tests/sweep/destruction/`). -/
def testOf (env : Env) (sh : Shape) (always : Bool := false) : GC Expr := do
  newStatement
  let e ← genE env .bool sh.exprDepth
  let c ← get
  newStatement
  let fixed := c.busy.isEmpty && c.locked.isEmpty
  pure (if fixed && (always || !env.features.numbers.isEmpty) then
    .binary .eq (.binary .mod (.place acc) (.int 3)) (.int 0) else e)

/-- `print(…)` of one to three numbers, `Bool`s, tuples of them, or values
of a struct or type parameter that conforms to `Writable`. Where an
argument may raise, such a value is a place: the model never destroys a
temporary one that a `print` made before (`g_print_temp_raises` in
`tests/sweep/raising/`). A `print` of a parameter leaves temporary ones
out, since the model destroys an owned parameter after them
(`u_print_param` in `tests/sweep/destruction/`). -/
def printStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  let n ← lift (between 1 3)
  let written := (env.structs.filter (·.writable)).map (.struct ·.name)
  let args ← (List.range n).mapM fun _ => do
    let t ← lift (pick (.int :: env.scalars ++ env.tuples.filter printable ++ written) .int)
    let whole := written.contains t
    let placed := env.isArchetype t || (← get).raises
    if whole && (placed || (← lift (chance 1 2))) then
      if let some p ← readPlace env t then return (.place p, false)
    pure (← genE env (if whole && placed then .int else t) sh.exprDepth, whole && !placed)
  let ofParam := args.any fun
    | (.place p, _) => (Place.root p).startsWith "p"
    | _ => false
  pure [.print ((args.filter fun (_, made) => !(ofParam && made)).map (·.1))]

/-- A statement that holds no block, and the statements it is: one drawn
by weight, or a `print` when three draws cannot be made here. -/
def simpleStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  newStatement
  let gs : List (Nat × GC (Option (List Stmt))) := [
    (4, do pure (some (← declStmt env sh))),
    (3, assignVar env sh),
    (2, assignPart env sh),
    (if env.features.lists then 2 else 0, appendStmt env sh),
    (if env.features.calls then 2 else 0, callStmt env sh),
    (if env.features.methods then 2 else 0, setterStmt env sh),
    (if env.features.raising then 5 else 0, raisingStmt env sh),
    (if env.traits.isEmpty then 0 else 3, traitStmt env sh),
    (if env.structs.any (·.archetype) then 4 else 0, archetypeStmt env),
    (if env.features.refs then 1 else 0, refStmt env sh),
    (if env.tuples.isEmpty then 0 else 2, unpackStmt env sh),
    (if env.tuples.isEmpty then 0 else 1, swapStmt env),
    (2, foldStmt env sh),
    (3, do pure (some (← printStmt env sh))),
    (1, pure (some [.pass]))]
  -- A statement that cannot be made here is drawn again, up to three
  -- times, so that the rarer ones are not crowded out by `print`.
  let draw : GC (Option (List Stmt)) := do
    attempt (← lift (weighted (gs.map fun (w, g) => (w, pure g)) (pure (pure none))))
  let r ← match ← draw with
    | some ss => pure ss
    | none => match ← draw with
      | some ss => pure ss
      | none => match ← draw with
        | some ss => pure ss
        | none => printStmt env sh
  newStatement
  pure r

end MojoGrimoireGen.Full
