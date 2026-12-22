import MojoGrimoireGen.Full.Stmt

/-!
The blocks of the generator over the whole subset (#501): `if` and
`else`, bounded `while` loops, and a declaration without a value that an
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
  | 0 => simpleStmt env sh
  | n + 1 => do
    let loops := if env.features.loops && (← get).depth < 2 then 2 else 0
    let g ← lift (weighted [
      (6, pure (simpleStmt env sh)),
      (2, pure (ifStmt env sh n)),
      (loops, pure (whileStmt env sh n)),
      (1, pure (deferredStmt env sh n))] (pure (simpleStmt env sh)))
    g
termination_by n => (n, 0, 0)

/-- `if c:` with a block, and an `else` block or none. -/
def ifStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let c ← genE env .bool sh.exprDepth
  newStatement
  let pre := (← get).vars
  let (yes, vy) ← inBlock (genBlock env sh n)
  if ← lift (chance 1 2) then
    modify fun ctx => { ctx with vars := pre }
    let (no, vn) ← inBlock (genBlock env sh n)
    modify fun ctx => { ctx with vars := join pre vy vn }
    pure [.ifElse c yes no]
  else
    modify fun ctx => { ctx with vars := join pre vy pre }
    pure [.ifElse c yes []]
termination_by (n, 3, 0)

/-- A `print` of a number or a `Bool` that the variable `v` holds in a part. -/
def printPart (env : Env) (v : Var) : List Stmt :=
  match (paths env v).find? (isScalar ·.2) with
  | some (p, _) => [.print [.place p]]
  | none => []

/-- `var k = 0`, then `while k < b:` with a block that ends `k = k + 1`.
The variables have their state from before the loop after it, and those
that the block stores into a part of are read. -/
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
  modify fun c => { c with depth := depth + 1, vars := pre.map ({ · with stored := false }) }
  let (body, post) ← inBlock (genBlock env sh n)
  let stored := pre.filter fun v => v.init && post.any fun w => w.name == v.name && w.stored
  modify fun c => { c with depth, vars := pre.map fun v =>
    { v with stored := v.stored || stored.any (·.name == v.name) } }
  let step : Stmt := .assign (.var k) (.binary .add (.place (.var k)) (.int 1))
  pure ([.decl k .int (some (.int 0)), .whileLoop cond (body ++ [step])] ++
    stored.reverse.flatMap (printPart env))
termination_by (n, 3, 0)

/-- `var x: T` with no value, then `if c:` and `else:`, each a block that
ends by giving `x` a value. -/
def deferredStmt (env : Env) (sh : Shape) (n : Nat) : GC (List Stmt) := do
  newStatement
  let t ← lift (pick (varTypes env) .int)
  let x ← declareFresh "u" t false
  let c ← genE env .bool sh.exprDepth
  newStatement
  let pre := (← get).vars
  let branch : GC (List Stmt) := do
    let ss ← genBlock env sh n
    newStatement
    markLocked x
    let e ← genE env t sh.exprDepth
    modifyVar x fun v => { v with init := true, minLen := 0 }
    newStatement
    pure (ss ++ [.assign (.var x) e])
  let (yes, vy) ← inBlock branch
  modify fun ctx => { ctx with vars := pre }
  let (no, vn) ← inBlock branch
  modify fun ctx => { ctx with vars := join pre vy vn }
  pure [.decl x t none, .ifElse c yes no]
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
