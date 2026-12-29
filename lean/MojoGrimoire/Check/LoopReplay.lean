import MojoGrimoire.Check.Quick.Declarations
import MojoGrimoire.Core.Equality
import MojoGrimoire.Core.Quick.Lookup

/-!
Checking nested loops (#914). A loop may need a second visit to its
body from the joined head. If that body contains another loop, it may
already have checked the inner body at exactly this state. Keep the
result of the inner loop's second visit, indexed by the entire state
after its condition. A hit skips the subtree, including all its events,
and restores its exact result. A miss still has the saved visits of
deeper loops to draw on. Each result belongs to one source scope in
one checking pass.

For a chain of loops that all join to the same head, work is linear
when the state and work per level are bounded. Distinct states can
force new visits. Only the
compiled entry to a block changes. The equations for each case below
must stay in step with Check.Block, as the equality proofs enforce.
-/

namespace MojoGrimoire.Check.LoopReplay

open MojoGrimoire.Core

local instance : DecidableEq Place := fun a b => decidable_of_iff _ (Place.beq_iff a b)
deriving instance DecidableEq for Access, VarState, Clause, ShapeStep, ChangeLog, Phase, Waiting, Stage, CheckError, InstEvent

/-- Whether two passes know the same of their callees, known at once when they
share it, as the bodies of a pass do. -/
instance : DecidableEq Resolutions := fun a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => match a, b with
    | ⟨r, cs, ms⟩, ⟨r', cs', ms'⟩ => decidable_of_iff (r = r' ∧ cs = cs' ∧ ms = ms') (by simp)

deriving instance DecidableEq for State

/-- Run a check now and, on success, return an equivalent check for a
later visit to the same code. -/
abbrev Replay := CheckM (CheckM Unit)

def remember (act : CheckM Unit) : Replay := do
  act
  pure act

/-- A single successful transition. Equality includes every field, even
the events, operand history and pending loop exits. -/
def save (act : CheckM Unit) : Replay := do
  let before ← get
  act
  let after ← get
  pure (fun s => if s = before then .ok ((), after) else act s)

theorem save_eq (act : CheckM Unit) : save act = remember act := by
  funext s
  change (do
    let (_, t) ← act s
    pure ((fun u => if u = s then Except.ok ((), t) else act u), t)) =
      (do let (_, t) ← act s; pure (act, t))
  cases h : act s with
  | error => rfl
  | ok r =>
    rcases r with ⟨⟨⟩, t⟩
    have e : (fun u => if u = s then Except.ok ((), t) else act u) = act := by
      funext u
      split
      · subst u; exact h.symm
      · rfl
    exact congrArg (fun a => Except.ok (a, t)) e

/-- Both forms of the loop rule. The first visit builds the reusable
body check. A second visit, if required, saves its transition. The
loop itself always keeps the events of its first visit. -/
def loop (prog : Program) (c : Expr) (exits : Bool) (body : Replay) : Replay := do
  let pre ← get
  checkCond prog c
  let s0 ← get
  if exits then
    set { s0.taking c true with loop := some s0.vars.length, breaks := none, continues := none }
  else set (s0.taking c true)
  let again ← body
  let e1 ← get
  let s1 := if exits then joinWithEdge e1 e1.continues else e1
  checkLoop pre s1
  let head := { pre with vars := List.zipWith joinMay pre.vars s1.vars,
                         stale := union pre.stale s1.stale }
  let replay ← if s1.live && head != pre then do
    set head
    checkCond prog c
    let c1 ← get
    if exits then
      set { c1 with loop := some c1.vars.length, breaks := none, continues := none }
    let second ← save again
    let e2 ← get
    let s2 := if exits then joinWithEdge e2 e2.continues else e2
    let exit := if s2.live then { c1 with vars := List.zipWith joinMay c1.vars s2.vars } else c1
    set (if exits then joinWithEdge (joinWithEdge (exit.taking c false) e1.breaks) e2.breaks else exit)
    modify fun s => { s with tries := joinTries e1.tries e2.tries }
    pure second
  else do
    set (if exits then joinWithEdge (s0.taking c false) e1.breaks else s0)
    modify fun s => { s with tries := e1.tries }
    pure again
  modify fun s => { (if exits then s else s.taking c false) with events := e1.events }
  pure replay

/-- The repeated body check is exactly the original scope check. -/
theorem loop_eq (prog : Program) (sig : FunDecl) (c : Expr) (body : List Stmt) :
    loop prog c (blockOwnExits body) (remember (checkScope prog sig body)) =
      (do checkStmt prog sig (.whileLoop c body); pure (checkScope prog sig body)) := by
  have bindIf {α β : Type} (p : Prop) [Decidable p] (x y : CheckM α) (f : α → CheckM β) :
      ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
    split <;> rfl
  rw [checkStmt]
  unfold loop
  cases blockOwnExits body <;>
    simp only [Bool.false_eq_true, ↓reduceIte, save_eq, remember, bind_assoc, pure_bind, bindIf]

def inScope (prog : Program) (act : CheckM Unit) : CheckM Unit := do
  let n := (← get).vars.length
  act
  endScope prog n

def branches (prog : Program) (c : Expr) (yes no : CheckM Unit) : CheckM Unit := do
  checkCond prog c
  let s0 ← get
  set (s0.taking c true)
  yes
  let s1 ← get
  restoreKeeping (s0.taking c false)
  no
  restoreKeeping (joinStates s1 (← get))

mutual
/-- Each check closes over its own subchecks. Repeating a branch or a
scope reruns its state changes, consulting saved visits inside it. -/
def stmt (prog : Program) (sig : FunDecl) : Stmt → Replay
  | .ifElse c yes no =>
    if guardedHead c || c == casesHead then remember (checkStmt prog sig (.ifElse c yes no))
    else do
      checkCond prog c
      let s0 ← get
      set (s0.taking c true)
      let left ← scope prog sig yes
      let s1 ← get
      restoreKeeping (s0.taking c false)
      let right ← scope prog sig no
      restoreKeeping (joinStates s1 (← get))
      pure (branches prog c left right)
  | .whileLoop c body => do
    let exits := blockOwnExits body
    let again ← loop prog c exits (scope prog sig body)
    pure (do let _ ← loop prog c exits (remember again); pure ())
  | s => remember (checkSimple prog sig s)

def scope (prog : Program) (sig : FunDecl) (b : List Stmt) : Replay := do
  let n := (← get).vars.length
  let again ← block prog sig b
  endScope prog n
  pure (inScope prog again)

def block (prog : Program) (sig : FunDecl) : List Stmt → Replay
  | [] => pure (pure ())
  | s :: rest => do
    prepareRefs prog s
    let first ← stmt prog sig s
    let next ← block prog sig rest
    pure (do prepareRefs prog s; first; next)
end

mutual
theorem stmt_eq (prog : Program) (sig : FunDecl) (s : Stmt) :
    stmt prog sig s = remember (checkStmt prog sig s) := by
  cases s
  case whileLoop c body =>
    simp only [stmt, scope_eq prog sig body, loop_eq, bind_assoc, pure_bind]
    simp [remember]
  case ifElse c yes no =>
    by_cases h : (guardedHead c || c == casesHead) = true
    · simp only [stmt, h, ite_true]
    simp only [Bool.or_eq_true, not_or] at h
    simp only [stmt, checkStmt, h.1, h.2, Bool.or_self, Bool.false_eq_true, ite_false, scope_eq prog sig yes, scope_eq prog sig no, remember,
      branches, bind_assoc, pure_bind]
  all_goals simp only [stmt, checkStmt]

theorem scope_eq (prog : Program) (sig : FunDecl) (b : List Stmt) :
    scope prog sig b = remember (checkScope prog sig b) := by
  simp only [scope, block_eq prog sig b, remember, checkScope, inScope, bind_assoc, pure_bind]

theorem block_eq (prog : Program) (sig : FunDecl) (b : List Stmt) :
    block prog sig b = remember (checkBlock prog sig b) := by
  cases b with
  | nil => simp only [block, checkBlock, remember, pure_bind]
  | cons s rest =>
    rw [block, checkBlock, stmt_eq prog sig s, block_eq prog sig rest]
    simp only [remember, bind_assoc, pure_bind]
end

/-- Avoid constructing replays for a straight-line block. -/
def run (prog : Program) (sig : FunDecl) (b : List Stmt) : CheckM Unit :=
  if b.any fun s => s matches .whileLoop .. | .ifElse .. then do
    let _ ← block prog sig b
    pure ()
  else Probe.straight prog sig none b

/-- Preserve the first rejection, or the complete final state on success. -/
@[csimp] theorem run_eq : checkBlock = run := by
  funext prog sig b
  unfold run
  split
  · simp [block_eq, remember]
  · exact (Probe.straight_eq prog sig none b).symm

end MojoGrimoire.Check.LoopReplay
