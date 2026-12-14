import MojoGrimoire.Interp.Args

/-!
The steps of a loop: its test, an iteration of its body, and how a
`break` or a `continue` leaves the body (#276). The innermost loop
catches the signal that either statement throws (`Signal.exited`), so a
`break` ends the loop and a `continue` goes on to its next test.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The private cursor of a `for`, with the three bounds of the remaining
range. No elements are materialized ahead of the body (#1029). -/
def rangeCursor (r : IntRange) : Value := .list [.int r.start, .int r.stop, .int r.step]

/-- Test the cursor `x` for another element, or take it if `advance`.
Advance before the body, even when it will continue or change an alias of
the loop variable. When no next element exists use the stop itself, so the
addition that would go past an endpoint of `Int` never wraps. -/
def rangeStep (env : Env) (x : Name) (advance : Bool) : EvalM Value := do
  let slot ← lookupVar env x
  let .list [.int a, .int b, .int d] ← readRef slot | stuck "invalid range cursor"
  let r := IntRange.mk a b d
  let count := r.length
  unless advance do return .bool (count != 0)
  if count == 0 then fail .indexOutOfBounds
  let next := if h : 1 < count then r.get ⟨1, h⟩ else b
  writeRef slot (rangeCursor { r with start := next })
  pure (.int a)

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
