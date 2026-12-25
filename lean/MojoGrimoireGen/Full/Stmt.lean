import MojoGrimoireGen.Full.Assign

/-!
The statements of the generator over the whole subset (#501): those of the
scalar fragment over every type, those of
`MojoGrimoireGen.Full.Assign`, calls and setters as statements, `_ =` discards, and `ref`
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
  let borrowed := (args.flatMap placesOf).filterMap fun p =>
    (c.var? (Place.root p)).bind fun v => if showsEnd v.ty then some v.name else none
  if fi.origin.isSome && borrowed.eraseDups.length > 1 then return none
  let call ← callExpr fi args
  pure (some [if fi.result == .noneType then .expr call else .discard call])

/-- Pins the variables `xs`, which a new reference refers into. A reference
to an element of one of them, which a loop binds, takes no new value from
then on: the compiler then rejects a later use of the new one
(`lp_ref_assigned` in `tests/sweep/transfers/`). -/
def pin (xs : List Name) : GC Unit := do
  let pinned (v : Var) : Var :=
    if xs.contains v.name then { v with pinned := true, frozen := true }
    else if v.element && v.roots.any (xs.contains ·) then { v with frozen := true }
    else v
  modify fun c => { c with vars := c.vars.map pinned }

/-- `ref r = p` for a struct place, or `ref r = f(…)` for a function that
returns a reference, or `ref r = p if c else q`: `r` and the roots that it
refers into are pinned. -/
def refStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  if !env.features.refs then return none
  let c ← get
  let refFuns := (callable env c).filter (·.origin.isSome)
  if !refFuns.isEmpty && (← lift (chance 1 2)) then
    let some fi ← choose? refFuns | pure none
    let args ← fi.params.mapM fun p => genArg env p sh.exprDepth
    let some args := args.mapM id | pure none
    let roots := (args.flatMap placesOf).map Place.root
    pin roots
    let c' ← get
    let mutable := roots.all fun x => (c'.var? x).any (·.mutable)
    let r ← lift (fresh "r")
    let roots := roots.flatMap fun x => x :: ((c'.var? x).map (·.roots)).getD []
    declare { name := r, ty := fi.result, mutable, pinned := true, depth := c.depth, roots }
    pure (some [.refDecl r (← callExpr fi args)])
  else
    if env.features.conditionals && (← lift (chance 2 3)) then
      let several := fun si : SInfo => 2 ≤
        ((readablePlaces env c (.struct si.name)).filter fun (p, v) => namesStorage v .noneType p).length
      let some si ← choose? (env.structs.filter several) | return none
      let t := Ty.struct si.name
      if let some (e, vs) ← attempt (conditionalPlace t (condition env 1) (readablePlaces env · t)) then
        pin (vs.map (·.name))
        let r ← lift (fresh "r")
        declare { name := r, ty := t, mutable := vs.all (·.mutable), pinned := true, depth := c.depth,
                  roots := (vs.map (·.name)).eraseDups }
        return some [.refDecl r e]
    let options := c.vars.flatMap fun v =>
      if readable c v && !v.counter then
        (paths env v).filterMap fun (p, t) => match t with
          | .struct _ => some (p, t, v)
          | _ => none
      else []
    let some (p, t, v) ← choose? options | pure none
    pin (v.name :: v.roots)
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
body may own. A copy of a place is explicit, since the compiler makes an
implicit one into a variable that nothing uses in a generic function alone
(`cu_generic` in `tests/sweep/transfers/`). -/
def archetypeStmt (env : Env) : GC (Option (List Stmt)) := do
  let some si ← choose? (env.structs.filter fun si => si.archetype && si.owned) | pure none
  let t := Ty.struct si.name
  let owned : Expr → Expr
    | .place p => .copy p
    | e => e
  if ← lift (chance 1 3) then
    let c ← get
    let some v ← choose? (c.vars.filter fun v => v.ty == t && v.mutable && !v.pinned && !v.frozen &&
      lockable c v) | pure none
    markLocked v.name
    let some e := (← archetypeOf env t).map owned | pure none
    modifyVar v.name fun w => { w with init := true }
    pure (some [.assign (.var v.name) e])
  else
    let some e := (← archetypeOf env t).map owned | pure none
    let v ← lift (fresh "v")
    declare { name := v, ty := t, kept := true, depth := (← get).depth }
    pure (some [.decl v (if ← lift (chance 1 2) then t else .unknown) (some e)])

/-- The test of an `if`: a `Bool` expression, or a string. One that reads no variable
gives way to a test of the checksum when `always` holds, or when the
program has strings or number types besides `Int`: the compiler decides a test of
constants of these before it runs, and takes the branch it skips for dead
code, which the model does only for `Int` and `Bool` (`u_const_if_typed` in
`tests/sweep/destruction/`). -/
def testOf (env : Env) (sh : Shape) (always : Bool := false) : GC Expr := do
  newStatement
  let text ← if env.features.strings && (← lift (chance 1 8)) then readPlace env .string else pure none
  let e ← match text with
    | some p => pure (.place p)
    | none => genE env .bool sh.exprDepth
  let c ← get
  newStatement
  let fixed := c.busy.isEmpty && c.locked.isEmpty
  pure (if fixed && (always || !env.features.numbers.isEmpty || env.features.strings) then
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
    let t ← lift (pick (.int :: env.scalars ++ (env.tuples ++ env.optionals).filter printable ++ written) .int)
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
    (2, inPlaceStmt env sh),
    (if env.optionals.isEmpty then 0 else 5, optionalStmt env sh),
    (if env.features.lists then 2 else 0, appendStmt env sh),
    (if env.features.calls then 2 else 0, callStmt env sh),
    (if env.features.methods then 4 else 0, setterStmt env sh),
    (if env.features.raising then 12 else 0, raisingStmt env sh),
    (if env.traits.isEmpty then 0 else 3, traitStmt env sh),
    (if env.structs.any (·.archetype) then 4 else 0, archetypeStmt env),
    (if env.features.refs then 1 else 0, refStmt env sh),
    (if env.tuples.isEmpty then 0 else 2, unpackStmt env sh),
    (if env.tuples.isEmpty then 0 else 1, swapStmt env),
    (if env.features.views then 12 else 0, viewStmt env (genE env · sh.exprDepth)),
    (if env.features.library then 9 else 0, libraryStmt env (varTypes env)),
    (if env.dicts.isEmpty then 0 else 9, dictStmt env (genE env · sh.exprDepth)),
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
