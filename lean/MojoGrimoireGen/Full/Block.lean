import MojoGrimoire.Parse.InferUnpack
import MojoGrimoireGen.Full.Loops

/-!
The blocks of the generator over the whole subset (#501): `if` and
`else`, bounded `while` and `for` loops, and a declaration without a value that an
`if` and `else` both give one, over every type.

A loop's test is its counter's bound, sometimes with a test of `Int` and
`Bool` variables alone: never a field, so that no test reads a field of a
value that the body replaces (D-0015). After the loop comes a `print` of
each variable from outside it that the body stores into a part of, so that
the store is not the variable's last use (D-0018).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- Runs `g` in a block of its own, and gives what it gives and the
variables at its end. The block's variables go out of scope after it. -/
def inBlock {α : Type} (g : GC α) : GC (α × List Var) := do
  let pre := (← get).vars
  let a ← g
  let post := (← get).vars
  modify fun c => { c with vars := restrict pre post }
  pure (a, post)

/-- A test of the `Int` and `Bool` variables that the statement may read,
which reads no field. -/
def scalarTest (c : Ctx) : G Expr :=
  let vars : Scalar.Ctx := c.vars.filterMap fun v =>
    if (v.ty == .int || v.ty == .bool) && readable c v then
      some { name := v.name, ty := v.ty, init := true }
    else none
  Scalar.genBool vars 1

mutual
/-- A statement with at most `n` more levels of blocks, as a list. -/
def genStmt (env : Env) (sh : Shape) : Nat → GC (List Stmt)
  | 0 => do
    if (← get).next?.isSome && (← lift (chance 1 5)) then exitStmt env sh else simpleStmt env sh
  | n + 1 => do
    let loops := if env.features.loops && (← get).depth < 2 then 2 else 0
    let g ← lift (weighted [
      (6, pure (simpleStmt env sh)),
      (2, pure (ifStmt env sh n)),
      (if env.optionals.isEmpty then 0 else 4, pure (heldStmt env sh n)),
      (if env.features.views then 2 else 0, pure (longStmt env sh n)),
      (loops, pure (whileStmt env sh n)),
      (if env.features.fors then 2 * loops else 0, pure (forStmt env sh n)),
      (if env.features.comptime && !(← get).inFinally then loops else 0, pure (comptimeForStmt env sh n)),
      (if (← get).next?.isSome then 3 else 0, pure (exitStmt env sh)),
      (if env.features.raising && !env.structs.any (·.archetype) then 3 else 0, pure (tryStmt env sh n)),
      (if (← get).raises then 2 else 0, pure (raiseStmt env sh)),
      (1, pure (deferredStmt env sh n))] (pure (simpleStmt env sh)))
    g
termination_by n => (n, 0, 0)

/-- `if c:` with a block, and an `else` block or none. In a program with
compile-time code, one in three is a `comptime if`. -/
def ifStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  let around := (← get).chosen
  let known ← if env.features.comptime && !(← get).inFinally then lift (chance 1 3) else pure false
  let c ← if known then do pure (.call "$ctif" [← constTest]) else testOf env sh
  modify fun ctx => { ctx with chosen := around || known }
  let pre := (← get).vars
  let (yes, vy) ← inBlock (genBlock env sh n)
  if ← lift (chance 1 2) then
    modify fun ctx => { ctx with vars := pre }
    let (no, vn) ← inBlock (genBlock env sh n)
    modify fun ctx => { ctx with vars := join pre vy vn, chosen := around }
    -- Under a `comptime if`, the parser gives an `else:` that holds one plain
    -- `if` a `pass` too, which tells it from an `elif`.
    let plain := match no with
      | [.ifElse (.call "$ctif" _) _ _] => false
      | [.ifElse _ _ _] => known
      | _ => false
    pure [.ifElse c yes (if plain then no ++ [.pass] else no)]
  else
    modify fun ctx => { ctx with vars := join pre vy pre, chosen := around }
    pure [.ifElse c yes []]
termination_by (n, 3, 0)

/-- `if o:`, or another test that the optional variable `o` holds a value,
with a block that may read the value, or take it first; or the test that it
is empty, whose `else` may. -/
def heldStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let c ← get
  let some v ← choose? (c.vars.filter fun v => (heldTy? v.ty).isSome && readable c v) | ifStmt env sh n
  let o := Expr.place (.var v.name)
  let (test, full) ← lift (pick [(o, true), (o, true), (isNone (.var v.name) true, true),
    (.binary .ne o noneLit, true), (.unary .not o, false), (isNone (.var v.name), false)] (o, true))
  let pre := c.vars
  let (yes, vy) ← inBlock do
    modifyVar v.name fun v => { v with minLen := 1 }
    newStatement
    let u := (heldTy? v.ty).getD .int
    let taken ← if ← lift (chance 1 2) then attempt (takeOf u) else pure none
    let first ← match taken with
      | some e => do pure [Stmt.decl (← declareFresh "v" u true) .unknown (some e)]
      | none => pure []
    pure (first ++ (← genBlock env sh n))
  modify fun ctx => { ctx with vars := pre }
  let (no, vn) ← if !full || (← lift (chance 1 3)) then inBlock (genBlock env sh n) else pure ([], pre)
  modify fun ctx => { ctx with vars := join pre vy vn }
  pure [if full then .ifElse test yes no else .ifElse test no yes]
termination_by (n, 4, 0)

/-- `if len(xs) > k:` for a list or a view, with a block that may read its
first elements. -/
def longStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let some (test, x, len) ← lengthTest | ifStmt env sh n
  let pre := (← get).vars
  let (yes, vy) ← inBlock do
    modifyVar x fun v => { v with minLen := max v.minLen len }
    genBlock env sh n
  modify fun ctx => { ctx with vars := join pre vy pre }
  pure [.ifElse test yes []]
termination_by (n, 4, 0)

/-- `var k = 0`, then `while k < b:` with a block that ends `k = k + 1`.
After the loop, the variables that the block stores into a part of are
read (`loopBody`). -/
def whileStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let k ← lift (fresh "c")
  let depth := (← get).depth
  declare { name := k, ty := .int, counter := true, depth }
  let bound ← lift (between 1 4)
  let cond0 : Expr := .binary .lt (.place (.var k)) (.int bound)
  let cond ← if ← lift (chance 1 4) then
      pure (.binary .and cond0 (← lift (scalarTest (← get))))
    else pure cond0
  let pre := (← get).vars
  let step : Stmt := .assign (.var k) (.binary .add (.place (.var k)) (.int 1))
  let (body, reads) ← loopBody env sh n [step] pre pre
  pure ([.decl k .int (some (.int 0)), .whileLoop cond (body ++ [step])] ++ reads)
termination_by (n, 3, 0)

/-- `for x in e:` with a block, sometimes after the declaration of a list. A list that the loop borrows is neither
changed nor moved in it. -/
def forStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  let made ← if ← lift (chance 1 2) then listFor env sh else pure []
  let head ← forHead env
  let pre := (← get).vars
  -- A loop over a slice reads a view that a new value for an element of the
  -- same list, which a loop around it binds, would end.
  let sliced := !(head.source matches .place _)
  let inner := pre.map fun v =>
    if head.borrowed.contains v.name then { v with pinned := true, frozen := true }
    else if sliced && v.element && v.roots.any head.borrowed.contains then { v with frozen := true }
    else v
  let (body, reads) ← loopBody env sh n [] pre (head.bound ++ inner)
  pure (made ++ head.loop body :: reads)
termination_by (n, 3, 0)

/-- `comptime for k in range(…):`, which no `break` or `continue` leaves. Its
variable is a constant. -/
def comptimeForStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let k ← lift (fresh "k")
  let b ← smallConst
  let range ← lift (pick [[b], [b], [.int 1, b], [.int 0, b, .int 2]] [b])
  let around := (← get).consts
  declareConst k .int true
  let pre := (← get).vars
  let env := { env with features := { env.features with exits := false } }
  let (body, reads) ← loopBody env sh n [] pre pre
  modify fun c => { c with consts := around }
  pure (.whileLoop (.call "$ctfor" [.call "range" range]) (.decl k .unknown none :: if body.isEmpty then [.pass] else body) :: reads)
termination_by (n, 3, 0)

/-- The block of a loop, where the statements `step` go before a `continue`,
and the `print`s that follow the loop. The variables are `pre` before the
loop and `inner` in its block; after it they are those of `pre`, without
the values that a `break` has moved. -/
def loopBody (env : Env) (sh : Shape) (n : Nat) (step : List Stmt) (pre inner : List Var) :
    GC (List Stmt × List Stmt) := do
  let around ← get
  modify fun c => { c with depth := around.depth + 1, breaks := [], leaving := false, caught := false
                           next? := if env.features.exits then some step else none,
                           vars := inner.map ({ · with stored := false }) }
  let (body, post) ← inBlock (genBlock env sh n)
  let after := afterLoop pre post (← get).breaks
  modify fun c => { c with depth := around.depth, breaks := around.breaks, leaving := around.leaving,
                           caught := around.caught, next? := around.next?, vars := after }
  let stored := after.filter fun v => v.init && post.any fun w => w.name == v.name && w.stored
  pure (body, stored.reverse.flatMap (printPart env))
termination_by (n, 2, 1)

/-- `var x: T` with no value, then `if c:` and `else:`, each a block that
ends by giving `x` a value. -/
def deferredStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let t ← lift (pick (varTypes env) .int)
  let x ← declareFresh "u" t false
  let c ← testOf env sh
  let pre := (← get).vars
  let branch : GC (List Stmt) := do
    let ss ← genBlock env sh n
    newStatement
    markLocked x
    let (e, held) ← if (heldTy? t).isSome then optionalFor env t sh.exprDepth else do
      pure (filling env t (← genE env t sh.exprDepth), false)
    modifyVar x fun v => { v with init := true, minLen := if held then 1 else 0, reset := true }
    newStatement
    pure (ss ++ .assign (.var x) e :: (← readResult env x e))
  let (yes, vy) ← inBlock branch
  modify fun ctx => { ctx with vars := pre }
  let (no, vn) ← inBlock branch
  modify fun ctx => { ctx with vars := join pre vy vn }
  pure [.decl x t none, .ifElse c yes no]
termination_by (n, 3, 0)

/-- A `try` statement, with an `except`, and sometimes an `else` and a
`finally`, or with a `finally` alone where an error may leave. The body
ends with a `raise` under an `if` half of the time, and whenever it holds a
loop. Only the `finally` gives a struct or tuple variable from outside the
statement another value whole, and the handler moves none. What the
handler uses of these the `else` does not move, and it is read after the
statement when its end shows, so that no value lives on for the handler
alone, and a `finally` that gives such a variable another value reads it
first (`e_cleanup_assigns` in `tests/sweep/finally/`). No `try` in a `finally` has a `finally` of its own, on which the
compiler crashes. -/
def tryStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let c ← get
  let pre := c.vars
  let catches ← if c.raises then lift (chance 5 6) else pure true
  let hasElse ← if catches then lift (chance 1 4) else pure false
  let hasFinally ← if c.inFinally then pure false
    else if catches then lift (chance 1 4) else pure true
  let pre := pre.map fun v => { v with moved := false, reset := false, kept := v.kept || showsEnd v.ty }
  modify fun c => { c with raises := true, caught := catches || c.caught, vars := pre }
  let (body, vb) ← inBlock do
    let ss ← genBlock env sh n
    if hasLoop ss || (← lift (chance 1 2)) then pure (ss ++ (← raiseStmt env sh)) else pure ss
  -- What follows raises to where the whole statement does.
  let normal := restrict pre vb
  modify fun c' => { c' with raises := c.raises, caught := c.caught, vars := normal }
  let caught := (interrupted pre [vb]).map fun v => { v with stays := v.stays || showsEnd v.ty }
  let (handler, vh) ← if catches then
      modify fun c' => { c' with vars := caught }
      let e ← if ← lift (chance 2 3) then some <$> lift (fresh "e") else pure none
      let (ss, vh) ← inBlock (genBlock env sh n)
      pure (caughtStmts e ++ ss, vh)
    else pure ([], caught)
  let handles (v : Var) := showsEnd v.ty && MojoGrimoire.Parse.Stmt.blockNames v.name handler
  modify fun c' => { c' with vars := normal.map fun v => { v with stays := v.stays || handles v } }
  -- A use of a view is one of its list.
  let viewed (v : Var) := (viewsOf { vars := caught } v.name).any fun w => handles { v with name := w.name }
  modify fun c' => { c' with vars := c'.vars.map fun v => { v with stays := v.stays || viewed v } }
  let (other, vo) ← if hasElse then inBlock (genBlock env sh n) else pure ([], normal)
  let normal := restrict normal vo
  let mut after := if catches then merge normal (restrict caught vh) else normal
  let ends := if catches then [vh, vb, vo] else [vb, vo]
  let mut last := []
  if hasFinally then
    let start := (interrupted pre ends).map fun v =>
      { v with moved := false, reset := false, kept := (c.var? v.name).any (·.kept) }
    modify fun c' => { c' with vars := start, raises := false, inFinally := true, next? := none }
    let (ss, vf) ← inBlock (genBlock env sh n)
    let given := start.filter fun v => v.init && showsEnd v.ty && vf.any fun w => w.name == v.name && w.reset
    last := given.reverse.flatMap (printPart env) ++ ss
    after := afterFinally after vf
  after := after.map fun v => match c.var? v.name with
    | some w =>
      let (moved, reset) := (v.moved || w.moved, v.reset || w.reset)
      { v with kept := w.kept, stays := w.stays, moved, reset }
    | none => v
  modify fun c' => { c' with raises := c.raises, inFinally := c.inFinally, next? := c.next?, vars := after }
  let used := after.filter fun v => env.features.deinits && v.init && handles v
  pure (tryCatch body (if catches then some handler else none) other last :: used.reverse.flatMap (printPart env))
termination_by (n, 3, 0)

/-- A block of one to `sh.blockLength` statements. -/
def genBlock (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  let len ← lift (between 1 sh.blockLength)
  genStmts env sh n len
termination_by (n, 2, 0)

/-- `len` statements. -/
def genStmts (env : Env) (sh : Shape) (n : Nat) : Nat → GC (List Stmt)
  | 0 => pure []
  | len + 1 => do
    let s ← genStmt env sh n
    pure (s ++ (← genStmts env sh n len))
termination_by len => (n, 1, len)
end

end MojoGrimoireGen.Full
