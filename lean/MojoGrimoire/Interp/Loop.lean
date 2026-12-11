import MojoGrimoire.Interp.Args

/-!
The steps of a loop: its test, an iteration of its body, and how a
`break` or a `continue` leaves the body (#276). The innermost loop
catches the signal that either statement throws (`Signal.exited`), so a
`break` ends the loop and a `continue` goes on to its next test.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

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

end MojoGrimoire.Interp
