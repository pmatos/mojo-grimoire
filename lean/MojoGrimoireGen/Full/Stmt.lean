import MojoGrimoireGen.Full.Value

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

open MojoGrimoire.Core MojoGrimoireGen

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
allow, the structs and `List[Int]`. -/
def varTypes (env : Env) : List Ty :=
  [.int, .int, .bool] ++ (if env.features.structs then env.structs.map (.struct ·.name) else []) ++
    (if env.features.lists then [.list .int] else [])

/-- Declares a fresh variable of type `t`, which holds a value or not, in
the innermost loop. -/
def declareFresh (pfx : String) (t : Ty) (init : Bool) (minLen : Nat := 0) : GC Name := do
  let x ← lift (fresh pfx)
  declare { name := x, ty := t, init, depth := (← get).depth, minLen }
  pure x

/-- `var x: T = e`, or `var x = e`, which inference types; a list is
declared with a literal of a few elements, whose number it then has. -/
def declStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  let t ← lift (pick (varTypes env) .int)
  match t with
  | .list u => do
    if ← lift (chance 2 3) then
      let n ← lift (below 4)
      let es ← (List.range n).mapM fun _ => genE env .int sh.exprDepth
      let x ← declareFresh "xs" t true n
      pure [.decl x t (some (.list .unknown es))]
    else
      let e ← genE env t sh.exprDepth
      let x ← declareFresh "xs" t true
      pure [.decl x (.list u) (some e)]
  | _ => do
    let e ← genE env t sh.exprDepth
    let annot ← if ← lift (chance 2 3) then pure t else pure .unknown
    let x ← declareFresh "v" t true
    pure [.decl x annot (some e)]

/-- `x = e` for a variable of type `t` that may be replaced whole: locked
first, so that `e` does not read it. -/
def assignVar (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let targets := c.vars.filter fun v => v.mutable && !v.pinned && !v.frozen && !v.counter &&
    lockable c v &&
    (v.ty != .list .int || v.depth == c.depth)
  let some v ← choose? targets | pure none
  markLocked v.name
  let e ← genE env v.ty sh.exprDepth
  modifyVar v.name fun w => { w with init := true, minLen := 0 }
  pure (some [.assign (.var v.name) e])

/-- `p.f = e`, `p.f.g = e` or `xs[k] = e` for a place whose root may
change, locked first. -/
def assignPart (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let fields := c.vars.flatMap fun v =>
    if v.mutable && !v.counter && !v.frozen && readable c v && lockable c v then
      ((paths env v).drop 1).map fun (p, t) => (p, t, v)
    else []
  let elements := (c.vars.filter fun v => v.ty == .list .int && v.mutable && !v.frozen &&
      readable c v &&
      lockable c v && v.minLen > 0).map fun v => (Place.index (.var v.name) (.int 0), Ty.int, v)
  let some (p, t, v) ← choose? (fields ++ elements) | pure none
  let p ← match p with
    | .index b _ => do pure (Place.index b (.int (← lift (below v.minLen))))
    | p => pure p
  markLocked v.name
  pure (some [.assign p (← genE env t sh.exprDepth)])

/-- `xs.append(e)`, after which `xs` has one more element. -/
def appendStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let some v ← choose? (c.vars.filter fun v => v.ty == .list .int && v.mutable && !v.frozen &&
    readable c v && lockable c v) | pure none
  markLocked v.name
  let e ← genE env .int sh.exprDepth
  modifyVar v.name fun w => { w with minLen := w.minLen + 1 }
  pure (some [.expr (.method (.var v.name) "append" [e])])

/-- A setter `p.s(e)` of a struct place whose root may change, as a
statement. -/
def setterStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  if !env.features.methods then return none
  let c ← get
  let options := env.structs.flatMap fun si => si.setters.flatMap fun (m, _) =>
    (mutablePlaces env c (.struct si.name)).map fun (p, v) => (p, v, m)
  let some (p, v, m) ← choose? options | pure none
  markLocked v.name
  pure (some [.expr (.method p m [← genE env .int sh.exprDepth])])

/-- A call as a statement: of a function that returns nothing, or `_ =` of
one that returns a value. -/
def callStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  if !env.features.calls then return none
  let some fi ← choose? env.funs | pure none
  let args ← fi.params.mapM fun p => genArg env p sh.exprDepth
  let some args := args.mapM id | pure none
  let call := Expr.call fi.name args
  pure (some [if fi.result == .noneType then .expr call else .discard call])

/-- `ref r = p` for a struct place, or `ref r = f(…)` for a function that
returns a reference: `r` and the root it refers into are pinned. -/
def refStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  if !env.features.refs then return none
  let c ← get
  let refFuns := env.funs.filter (·.origin.isSome)
  if !refFuns.isEmpty && (← lift (chance 1 2)) then
    let some fi ← choose? refFuns | pure none
    let args ← fi.params.mapM fun p => genArg env p sh.exprDepth
    let some args := args.mapM id | pure none
    let roots := args.filterMap fun | .place q => some (Place.root q) | _ => none
    for x in roots do modifyVar x fun v => { v with pinned := true, frozen := true }
    let c' ← get
    let mutable := roots.all fun x => (c'.var? x).any (·.mutable)
    let r ← lift (fresh "r")
    declare { name := r, ty := fi.result, mutable, pinned := true, depth := c.depth }
    pure (some [.refDecl r (.call fi.name args)])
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
    declare { name := r, ty := t, mutable := v.mutable, pinned := true, depth := c.depth }
    pure (some [.refDecl r (.place p)])

/-- Folds an `Int` or `Bool` place that the statement may read into the
checksum (`MojoGrimoireGen.Checksum`). -/
def foldStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let places := (readablePlaces env c .int).map (fun (p, v) => (p, v, Ty.int)) ++
    (readablePlaces env c .bool).map fun (p, v) => (p, v, Ty.bool)
  let some (p, v, t) ← choose? places | pure none
  markBusy v.name
  pure (some (fold sh.verbose (.place p) t))

/-- `print(…)` of one to three expressions of `Int` or `Bool`. -/
def printStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  let n ← lift (between 1 3)
  let args ← (List.range n).mapM fun _ => do
    genE env (← lift (pick [.int, .int, .bool] .int)) sh.exprDepth
  pure [.print args]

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
    (if env.features.refs then 1 else 0, refStmt env sh),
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
