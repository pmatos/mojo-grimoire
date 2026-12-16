import MojoGrimoire.Interp.Range

/-!
The steps of a loop: its test, an iteration of its body, and how a
`break` or a `continue` leaves the body (#276). The innermost loop
catches the signal that either statement throws (`Signal.exited`), so a
`break` ends the loop and a `continue` goes on to its next test.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- Test the private range copy `x` for another element, or take it if
`advance`. Only its current position changes. A field write may have
made a descending stride zero, in which case every step gives the same
element. No step depends on the number of iterations still affordable. -/
def rangeStep (env : Env) (x : Name) (advance : Bool) : EvalM Value := do
  let slot ← lookupVar env x
  let .struct s fs ← readRef slot | stuck "invalid range cursor"
  let some t := rangeType? (.struct s) | stuck "expected a range"
  match ← rangeProgression t fs with
  | .repeating value => pure (if advance then .int value else .bool true)
  | .finite r =>
    let count := r.length
    unless advance do return .bool (count != 0)
    if count == 0 then fail .indexOutOfBounds
    let next := if h : 1 < count then r.get ⟨1, h⟩ else r.stop
    let head := if t.form == .zero then "curr" else "start"
    writeRef ⟨slot.loc, slot.path ++ [.field head]⟩ (.int next)
    pure (.int r.start)

/-- Runs `act`, an iteration of a loop's body, and says whether the loop
goes on to its next test: it does when the body ends or a `continue`
leaves it, and not when a `break` does. A `break` or a `continue` gives
back the levels that the steps it leaves took (`nested`). -/
def iterate {α : Type} (act : EvalM α) : EvalM Bool := do
  let d := (← get).depth
  tryCatch (do let _ ← act; pure true) fun
    | .exited k => do modify ({ · with depth := d }); pure (k == .continueLoop)
    | e => throw e

/-- One test of a loop in the scope `env`: when `test` gives `True`, runs
`body`, an iteration, and then `next`, the loop's next test, unless a
`break` left the body; otherwise the loop ends in `env`. -/
def loopTest (env : Env) (test : EvalM Value) (body next : EvalM Env) : EvalM Env := do
  if ← asBool (← test) then
    if ← iterate body then next else pure env
  else pure env

/-- Enter a protected scope. The sentinel separates the locals a
transfer leaves behind from the bindings the next clause can still see.
Its reference is never read. -/
def protectedEnv (env : Env) : Env :=
  ("$scope", ⟨⟨0, []⟩, false, .noneType, false⟩) :: env

/-- An exception skips the remaining statements, including any scheduled
destruction. A return must leave the outer bindings live until cleanup
has run. Unwind the bindings through the nearest protected boundary. -/
def unwindStep (env : Env) (release : Env → EvalM Unit) (step : EvalM Env) : EvalM Env := do
  let d := (← get).depth
  tryCatch step fun
    | s@(.raised _) | s@(.returned _) => do
      modify ({ · with depth := d })
      release (env.takeWhile (·.1 != "$scope"))
      throw s
    | s => throw s

/-- Run cleanup once on either normal or abrupt completion. A signal
from cleanup supersedes the pending one. Machine failures bypass handlers. -/
def runFinally (body cleanup : EvalM Env) : EvalM Unit := do
  let d := (← get).depth
  let pending ← tryCatch (do discard body; pure none) fun
    | .error e => fail e
    | s => do modify ({ · with depth := d }); pure (some s)
  discard cleanup
  if let some s := pending then throw s

/-- Only exceptions from the protected body go to the handler. Neither
a handler nor an `else` suite catches its own errors. Resume at the
entry depth, preserving stores and output. -/
def runHandler (env : Env) (body : EvalM Env) (handler : Env → EvalM Env)
    (success : EvalM Env) : EvalM Unit := do
  let d := (← get).depth
  let err ← tryCatch (do discard body; pure none) fun
    | .raised msg => do modify ({ · with depth := d }); pure (some msg)
    | s => throw s
  match err with
  | some msg =>
    let r ← alloc (.error msg)
    discard (handler (("$exception", ⟨r, false, .struct "Error", false⟩) :: env))
  | none => discard success

/-- A guarded statement has two scoped blocks just like a conditional.
The private head identifies how control passes between them. -/
def runBranches (env : Env) (test : Expr → EvalM Value)
    (run : Env → List Stmt → EvalM Env) (c : Expr) (a b : List Stmt) : EvalM Env := do
  match c with
  | .call "$finally" [] => runFinally (run (protectedEnv env) a) (run env b)
  | .call "$try" [] =>
    let (body, success) := match a with
      | [.ifElse (.call "$success" []) body success] => (body, success)
      | _ => (a, [])
    runHandler env (run (protectedEnv env) body) (fun inner => run inner b) (run env success)
  | _ =>
    let blk := if ← asBool (← test c) then a else b
    discard (nested 1 (run env blk))
  pure env

end MojoGrimoire.Interp
