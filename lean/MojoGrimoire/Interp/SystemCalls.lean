import MojoGrimoire.Check.SystemCalls
import MojoGrimoire.Core.Library
import MojoGrimoire.Interp.Environment
import MojoGrimoire.Interp.Turn

/-!
What a call of a function of the environment or of the clock does (#1906,
`MojoGrimoire.Check.systemSig`): it gives a value, and changes what the
program finds around it.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- What the function `f` gives for the arguments `args` in the surroundings
`s`, and those that it leaves. A `sleep` has no end when the number of seconds
is infinite or no number. -/
def systemResult (f : Name) (args : List Value) (s : System) : Answer (Value × System) :=
  let changed (r : Option System) : Answer (Value × System) := .done (.bool r.isSome, r.getD s)
  let (now, later) := s.readClock
  match f, args with
  | "getenv", [.string x, .string d] => .done (.string ((s.variable? x).getD d), s)
  | "setenv", [.string x, .string v, .bool o] => changed (s.setVariable x v o)
  | "unsetenv", [.string x] => changed (s.unsetVariable x)
  | "perf_counter_ns", [] | "monotonic", [] => .done (.int now, later)
  | "global_perf_counter_ns", [] => .done (integerValue .uint64 now, later)
  | "perf_counter", [] => .done (.ofNumber (.float (.round .float64 (.finite (now / 1000000000)))), later)
  | "sleep", [v] =>
    match v.number? with
    | some (.float x) => slept x.value
    | some (.literal x) => slept x
    | _ => .outside "a `sleep` for no number of seconds"
  | "sleep whole", [v] => match v.toInt with
    | some n => waited n
    | none => .outside "a `sleep` for no number of seconds"
  | _, _ => .outside s!"a call of `{f}` on such arguments"
where
  waited (seconds : Rat) : Answer (Value × System) := .done (.none, s.wait seconds)
  slept : FloatNumber → Answer (Value × System)
    | .finite q => waited q
    | .negativeZero | .infinity true => .done (.none, s)
    | _ => .outside "a `sleep` with no end"

/-- Runs the function `f` on the arguments `args`. None of these functions
fails as an operation on a file does. -/
def systemStep (f : Name) (args : List Value) : EvalM Value := do
  let clock : EvalM Nat := do pure (((← get).system.map (·.clock)).getD 0)
  let before ← clock
  if environmentFunctions.contains f then
    readVariables
    match f, args with
    | "setenv", [.string x, _, .bool o] =>
      if o || (((← get).system.bind (·.variable? x)).isNone) then releaseVariable x
    | "unsetenv", [.string x] => releaseVariable x
    | _, _ => pure ()
  match ← onSystem (systemResult f args) with
  | .ok v =>
    if f.startsWith "sleep" then
      let slept := (← clock) - before
      discard (onSystem fun s => .done ((), { s with clock := before }))
      waitFor slept
    pure v
  | .error _ => throw (.error (.stuck s!"`{f}` failed"))

end MojoGrimoire.Interp
