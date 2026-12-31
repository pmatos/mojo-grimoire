import MojoGrimoire.Interp.Machine

/-!
How a run uses what surrounds it: its files, its input and what the C library keeps (#1907).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- Does an operation on what surrounds the run, and gives its result or its
error. Code that runs at compile time has no surroundings, and fails. -/
def askSystem {α : Type} (act : System → Answer (α × System)) : StepM (Except FileError α) := do
  let some s ← modifyGet fun m => (m.system, { m with system := none })
    | stuck "a use of what surrounds a run, at compile time"
  match act s with
  | .done (a, s) => modify fun m => { m with system := some s }; pure (.ok a)
  | .failed e => modify fun m => { m with system := some s }; pure (.error e)
  | .outside what => modify fun m => { m with system := some s }; throw (.outside what)

/-- The status of a program that a write to a pipe that nobody can read ends, as a shell gives it. -/
def brokenPipeStatus : Int := 141

/-- `askSystem` for what may write to a pipe. A write to one that nobody can read ends the program at once, whoever
asks for it (#2509): what C still keeps of its output is lost, and nothing more runs. -/
def signalled {α : Type} (act : System → Answer (α × System)) : StepM (Except FileError α) := do
  let r ← askSystem act
  if r matches .error .brokenPipe then
    modify fun m => { m with system := m.system.map fun s => { s with foreign := { s.foreign with atEnd := [], output := .empty } } }
    fail (.exited brokenPipeStatus)
  pure r

/-- `signalled` for a function of C, which has the number of an error as that of
its last one (#2086). -/
def onSystem {α : Type} (act : System → Answer (α × System)) : StepM (Except FileError α) := do
  let r ← signalled act
  if let .error e := r then
    modify fun m => { m with system := m.system.map fun s => { s with foreign := { s.foreign with error := e.number } } }
  pure r

end MojoGrimoire.Interp
