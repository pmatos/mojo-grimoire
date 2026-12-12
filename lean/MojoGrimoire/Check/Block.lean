import MojoGrimoire.Check.Params
import MojoGrimoire.Check.StmtEquations

/-!
The checking of blocks: the statements of a block in order, the conditions
of `if` and loops, and the joins of their branches and iterations. A body
starts from the states its parameters enter in (`paramState`,
`bodyStates`), including the `None`-typed receiver that the compiler gives a
method that declares its `self` `out` outside `__init__`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How a method that is not `__init__` and declares its `self` `out` holds
it: the compiler gives that `self` the type `None`, so it has no field, no
initializer and is never built, and reading it is a use of an uninitialized
value. -/
def outSelfState (prm : Param) : VarState :=
  ⟨prm.name, .noneType, .constructing, [], [], [], [], [[]]⟩

/-- The states of the parameters of `fd` on entry to its body: as
`paramState` gives each, but the `self` of a method that is not `__init__`
and declares `out self`, which is `outSelfState`. Another `out` parameter,
the result of a function or a method, is `paramState`'s: a free function's
`out` parameter named `self` is outside the subset. -/
def bodyStates (fd : FunDecl) : List VarState :=
  fd.params.reverse.map fun prm =>
    if prm.conv == .out && prm.name == "self" && fd.name != "__init__" then outSelfState prm
    else paramState prm

/-- The state of each parameter has the parameter's name. -/
theorem bodyStates_names (fd : FunDecl) :
    (bodyStates fd).map VarState.name = (fd.params.map Param.name).reverse := by
  simp only [bodyStates, List.map_map, List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro prm _
  cases c : prm.conv <;> simp [c, paramState, outSelfState] <;> split <;> rfl

/-- `bodyStates` depends only on a declaration's parameters and name. -/
theorem bodyStates_congr {fd fd' : FunDecl} (params : fd'.params = fd.params) (names : fd'.name = fd.name) :
    bodyStates fd' = bodyStates fd := by
  simp only [bodyStates, params, names]

/-- A declaration whose parameters are not `out` starts its body from the
states that `paramState` gives. -/
theorem bodyStates_of_no_out (fd : FunDecl) (ordinary : ∀ prm ∈ fd.params, prm.conv ≠ .out) :
    bodyStates fd = fd.params.reverse.map paramState := by
  simp only [bodyStates]
  apply List.map_congr_left
  intro prm mem
  have hb : (prm.conv == .out) = false :=
    beq_eq_false_iff_ne.mpr (ordinary prm (List.mem_reverse.mp mem))
  simp [hb]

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
conditions and their blocks. Edges ruled out by a literal condition
(`canTake`) start dead. They contribute no flow error, break, continue
or initialization to a join, but all their names and types are checked.
A loop's body is checked from the state its test leaves. The state at
its next test joins those that the end of
its body and its `continue` statements leave; the state after the loop
joins the state that its test leaves when it fails, the first time or
once the body has run, with those that its `break` statements leave
(#276). A body with no `break` or `continue` of its own
(`blockOwnExits`) has nothing to join, and its loop is checked without
them, as it was before #276: the soundness proofs of the fragments, whose
bodies have none, follow that rule. -/
def checkStmt (prog : Program) (sig : FunDecl) (s : Stmt) : CheckM Unit :=
  match s with
  | .ifElse c thenBlock elseBlock => do
    checkCond prog c
    let s0 ← get
    set (s0.taking c true)
    checkScope prog sig thenBlock
    let s1 ← get
    restoreKeeping (s0.taking c false)
    checkScope prog sig elseBlock
    restoreKeeping (joinStates s1 (← get))
  | .whileLoop c body =>
    if blockOwnExits body then do
      let pre ← get
      checkCond prog c
      let s0 ← get
      set { s0.taking c true with loop := some s0.vars.length, breaks := none, continues := none }
      checkScope prog sig body
      let e1 ← get
      let s1 := joinWithEdge e1 e1.continues
      checkLoop pre s1
      let head := { pre with vars := List.zipWith joinMay pre.vars s1.vars,
                             stale := union pre.stale s1.stale,
                             interior := union pre.interior s1.interior }
      if s1.live && head != pre then
        set head
        checkCond prog c
        let c1 ← get
        set { c1 with loop := some c1.vars.length, breaks := none, continues := none }
        checkScope prog sig body
        let e2 ← get
        let s2 := joinWithEdge e2 e2.continues
        let exit := if s2.live then { c1 with vars := List.zipWith joinMay c1.vars s2.vars } else c1
        set (joinWithEdge (joinWithEdge (exit.taking c false) e1.breaks) e2.breaks)
      else set (joinWithEdge (s0.taking c false) e1.breaks)
      modify fun s => { s with events := e1.events }
    else do
      let pre ← get
      checkCond prog c
      let s0 ← get
      set (s0.taking c true)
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
      modify fun s => { s.taking c false with events := s1.events }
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

/-- A block checks its head after resetting the operand history, then
checks its tail. -/
theorem checkBlock_cons (prog : Program) (sig : FunDecl) (s : Stmt) (rest : List Stmt) :
    checkBlock prog sig (s :: rest) =
      (do
        modify fun st => { st with changes := [] }
        checkStmt prog sig s
        checkBlock prog sig rest) := by
  simp only [checkBlock]

/-- The empty block succeeds without changing the state. -/
theorem checkBlock_nil (prog : Program) (sig : FunDecl) :
    checkBlock prog sig [] = pure () := by
  simp only [checkBlock]

/-- An expression statement is validated as a simple statement. -/
theorem checkStmt_expr (prog : Program) (sig : FunDecl) (e : Expr) :
    checkStmt prog sig (.expr e) = checkSimple prog sig (.expr e) := by
  simp [checkStmt]

end MojoGrimoire.Check
