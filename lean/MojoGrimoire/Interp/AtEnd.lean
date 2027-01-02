import MojoGrimoire.Interp.OutputText
import MojoGrimoire.Interp.Threads

/-!
What happens after `main` (#1907, #2086): the C library calls the functions that the program gave
to `atexit`, the last one first, whether `main` returns, raises or calls `exit`. Before that, an error
that leaves `main` is written to the number 2 (#2509).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the C library still does something after a run that ends with `result`. -/
def endsInOrder : Except Signal Result → Bool
  | .ok _ | .error (.raised ..) | .error (.error (.exited _)) => true
  | _ => false

/-- What a program writes to the number 2 when the error with the text `text` leaves its `main`. -/
def unhandledText (text : String) : String :=
  "stack trace was not collected. Enable stack trace collection with environment variable `MODULAR_DEBUG=stack-trace-on-error`\n" ++
    s!"Unhandled exception caught during execution: {text}\n"

/-- The end of `main`, or of a function that the C library calls after it, with the report of what stopped it, where something else than the error output of the
program has the number 2. The error output itself gets none, since the outcome of the run says it. The report of a
failed check names a file and addresses of the machine, so what it writes is not known. -/
def reported (ended : Except Signal Result × Machine) : Except Signal Result × Machine :=
  let target := (ended.2.system.bind (·.opened.lookup 2)).map (·.target)
  if target.all fun (t : OpenTarget) => t == .output 2 || t == .null then ended else
  match ended with
  | (.error (.raised (.error text) e), m) =>
    match (writeText 2 (unhandledText text)).run m with
    | (.ok _, m) => (.error (.raised (.error text) e), m)
    | (.error stop, m) => (.error stop, m)
  | (.error (.error .indexOutOfBounds), m) | (.error (.error .negativePower), m) =>
    (.error (.outside "the report of a failure that does not go to the error output"), m)
  | _ => ended

/-- An end with the error output in its place stays as it is. -/
theorem reported_none (ended : Except Signal Result × Machine)
    (own : (ended.2.system.bind (·.opened.lookup 2)).map (·.target) = some (.output 2)) : reported ended = ended := by
  simp [reported, own]

/-- Calls the functions that are left for the end of the run, which has the result `result`
so far. One of them may add another, and an `exit` in one goes on with the next.
There are at most `n`. -/
def finishRun (prog : Program) (fuel : Nat) :
    (n : Nat) → Except Signal Result × Machine → Except Signal Result × Machine
  | 0, (_, m) => (.error (.error .outOfFuel), m)
  | n + 1, (result, m) =>
    let left := (m.system.map (·.foreign.atEnd)).getD []
    if left.isEmpty || !endsInOrder result then (result, m) else
      let m := { m with system := m.system.map fun s => { s with foreign.atEnd := left.tail } }
      match left.head?.bind (findFun prog) with
      | none => (.error (.error (.stuck "no function to call at the end")), m)
      | some fd =>
        let (ended, m) := reported (runThreads prog fuel (callFun prog fuel fd []) m)
        finishRun prog fuel n (if ended matches .ok _ then result else ended, m)

/-- With no function to call, a run ends as it did. -/
theorem finishRun_none (prog : Program) (fuel n : Nat) (r : Except Signal Result × Machine)
    (none : (r.2.system.map (·.foreign.atEnd)).getD [] = []) : finishRun prog fuel (n + 1) r = r := by
  simp [finishRun, none]

end MojoGrimoire.Interp
