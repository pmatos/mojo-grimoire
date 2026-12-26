import MojoGrimoire.Interp.Threads

/-!
What happens after `main` (#1907, #2086): the C library calls the functions that the program gave
to `atexit`, the last one first, whether `main` returns, raises or calls `exit`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the C library still does something after a run that ends with `result`. -/
def endsInOrder : Except Signal Result → Bool
  | .ok _ | .error (.raised ..) | .error (.error (.exited _)) => true
  | _ => false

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
        let (ended, m) := runThreads prog fuel (callFun prog fuel fd []) m
        finishRun prog fuel n (if ended matches .ok _ then result else ended, m)

/-- With no function to call, a run ends as it did. -/
theorem finishRun_none (prog : Program) (fuel n : Nat) (r : Except Signal Result × Machine)
    (none : (r.2.system.map (·.foreign.atEnd)).getD [] = []) : finishRun prog fuel (n + 1) r = r := by
  simp [finishRun, none]

end MojoGrimoire.Interp
