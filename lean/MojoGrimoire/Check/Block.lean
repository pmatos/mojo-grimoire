import MojoGrimoire.Check.Stmt

/-!
The checking of blocks: the statements of a block in order, the conditions
of `if` and loops, and the joins of their branches and iterations.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Checks the condition `c` of an `if` or a loop: it must be a `Bool`. The
test of an `Int` or a list is `typeMismatch` in a program where a
constant test makes code dead (`rejectFolded`, #346). -/
def checkCond (prog : Program) (c : Expr) : CheckM Unit := do
  let t ← checkExpr prog c
  if c matches .unary .truth _ then rejectFolded
  expect .bool t

mutual
/-- Checks the statement `s` of the function `sig`. A statement that holds
no block is checked by `checkSimple`; an `if` and a loop check their
conditions and their blocks. -/
def checkStmt (prog : Program) (sig : FunDecl) (s : Stmt) : CheckM Unit :=
  match s with
  | .ifElse c thenBlock elseBlock => do
    checkCond prog c
    let s0 ← get
    checkScope prog sig thenBlock
    let s1 ← get
    restoreKeeping s0
    checkScope prog sig elseBlock
    restoreKeeping (joinStates s1 (← get))
  | .whileLoop c body => do
    let pre ← get
    checkCond prog c
    let s0 ← get
    checkScope prog sig body
    let s1 ← get
    checkLoop pre s1
    let head := { pre with vars := List.zipWith joinMay pre.vars s1.vars,
                           stale := union pre.stale s1.stale,
                           interior := union pre.interior s1.interior }
    if s1.live && head != pre then
      set head
      checkCond prog c
      let c1 ← get
      checkScope prog sig body
      let s2 ← get
      set (if s2.live then { c1 with vars := List.zipWith joinMay c1.vars s2.vars } else c1)
    else set s0
    modify fun s => { s with events := s1.events }
  | s => checkSimple prog sig s

/-- Checks the block `b` as a scope of its own. -/
def checkScope (prog : Program) (sig : FunDecl) (b : List Stmt) : CheckM Unit := do
  let n := (← get).vars.length
  checkBlock prog sig b
  endScope prog n

/-- Checks the statements of a block in order. -/
def checkBlock (prog : Program) (sig : FunDecl) : List Stmt → CheckM Unit
  | [] => pure ()
  | s :: rest => do
    modify fun st => { st with changes := [] }
    checkStmt prog sig s
    checkBlock prog sig rest
end

/-- An expression statement is validated as a simple statement. -/
theorem checkStmt_expr (prog : Program) (sig : FunDecl) (e : Expr) :
    checkStmt prog sig (.expr e) = checkSimple prog sig (.expr e) := by
  simp [checkStmt]

end MojoGrimoire.Check
