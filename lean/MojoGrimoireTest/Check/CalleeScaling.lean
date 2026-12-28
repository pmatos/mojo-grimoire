import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
The cost of one more call in a long program (#979). How a callee resolves
depends on the program alone, so a pass finds it once and a call looks it up.
A call then costs the same however many functions the program has. Where each
call goes through the functions for the declarations of its callee, it costs
more the more there are.

To go through a list allocates nothing, so the heartbeats that
`MojoGrimoireTest.Check.Scaling` counts miss it. This test reads the time that
its thread has had on a processor, which leaves out the time that it waits
while other work runs, and takes the least of several runs.
-/

namespace MojoGrimoireTest.Check.CalleeScaling

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The nanoseconds that this thread has run, where the system tells, and
otherwise the time. -/
private def threadTime : IO Nat := do
  try
    let stat ← IO.FS.readFile "/proc/thread-self/schedstat"
    match (stat.splitOn " ").head?.bind (·.toNat?) with
    | some t => pure t
    | none => IO.monoNanosNow
  catch _ => IO.monoNanosNow

/-- A program of eight overloaded functions, which `main` calls in `rounds`
statements of eight nested calls. -/
private def source (rounds : Nat) : String :=
  let funs := (List.range 8).map fun i =>
    s!"def f{i}(x: Int) -> Int:\n    return x\n\ndef f{i}(x: Bool) -> Bool:\n    return x\n"
  let line := "    t = f0(f1(f2(f3(f4(f5(f6(f7(t))))))))\n"
  "\n".intercalate funs ++ "\ndef main():\n    var t = 1\n" ++ String.join (List.replicate rounds line) ++
    "    print(t)\n"

/-- The program of `rounds` statements with `n` more functions, which nothing calls. -/
private def program (n rounds : Nat) : IO Program :=
  match parse (source rounds) with
  | .ok prog =>
    let idle := (List.range n).map fun i =>
      { name := s!"idle{i}", params := [], result := .noneType, body := [.pass] }
    pure { prog with funs := prog.funs ++ idle, order := [] }
  | .error _ => throw (IO.userError "the program does not parse")

/-- The least time of five runs of the check of each of two programs, taken in
turn. -/
private def least (check : Program → Bool) (p q : Program) : IO (Nat × Nat) := do
  let run (p : Program) : IO Nat := do
    let start ← threadTime
    unless check p do throw (IO.userError "the program is rejected")
    pure ((← threadTime) - start)
  let mut best := (← run p, ← run q)
  for _ in List.range 4 do
    best := (min best.1 (← run p), min best.2 (← run q))
  pure best

/-- What 160 more calls cost in a program with `n` functions that nothing calls. -/
private def moreCalls (check : Program → Bool) (n : Nat) : IO Nat := do
  let (few, many) ← least check (← program n 5) (← program n 25)
  pure (many - few)

/-- Fails unless the calls cost less than twice as much in a program with 2,000
functions more. -/
private def steady (check : Program → Bool) : IO Unit := do
  let small ← moreCalls check 40
  let large ← moreCalls check 2040
  unless large < 2 * small do
    throw (IO.userError s!"160 calls took {small} ns among 40 functions and {large} ns among 2040")

#eval steady fun p => (checkedElaboration p).isOk

end MojoGrimoireTest.Check.CalleeScaling
