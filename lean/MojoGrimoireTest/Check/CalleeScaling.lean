import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
The cost of one more call in a long program (#979). How a callee resolves
depends on the program alone, so a pass finds it once and a call looks it up.
A call then costs the same however many functions the program has. Where each
call resolves its callee again, it goes through the functions for the overloads
of the name, and costs more the more there are.

The work is counted in heartbeats, the allocations that Lean counts, which do
not depend on the machine or its load. To go through the functions as they are
stored allocates nothing, so in a program that stores them in the order of its
declarations the count misses it. Here the order differs, and `matchingFuns`
then builds the list of the functions in declaration order each time.
-/

namespace MojoGrimoireTest.Check.CalleeScaling

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A program of eight overloaded functions, which `main` calls in `rounds`
statements of eight nested calls. -/
private def source (rounds : Nat) : String :=
  let funs := (List.range 8).map fun i =>
    s!"def f{i}(x: Int) -> Int:\n    return x\n\ndef f{i}(x: Bool) -> Bool:\n    return x\n"
  let line := "    t = f0(f1(f2(f3(f4(f5(f6(f7(t))))))))\n"
  "\n".intercalate funs ++ "\ndef main():\n    var t = 1\n" ++ String.join (List.replicate rounds line) ++
    "    print(t)\n"

/-- The program of `rounds` statements with `n` more functions, which nothing
calls: stored last, and declared first. -/
private def program (n rounds : Nat) : IO Program :=
  match parse (source rounds) with
  | .ok prog =>
    let idle := (List.range n).map fun i =>
      { name := s!"idle{i}", params := [], result := .noneType, body := [.pass] }
    let first := (List.range n).map fun i => .func (prog.funs.length + i)
    pure { prog with funs := prog.funs ++ idle, order := first ++ prog.order }
  | .error _ => throw (IO.userError "the program does not parse")

/-- The heartbeats that the check of `prog` takes. -/
private def cost (prog : Program) : IO Nat := do
  let start ← IO.getNumHeartbeats
  unless (checkedElaboration prog).isOk do throw (IO.userError "the program is rejected")
  pure ((← IO.getNumHeartbeats) - start)

/-- What 160 more calls cost in a program with `n` functions that nothing
calls. A first, discarded count takes the one-time cost of starting the work. -/
private def moreCalls (n : Nat) : IO Nat := do
  let few ← program n 5
  let many ← program n 25
  let _ ← cost few
  let less ← cost few
  pure ((← cost many) - less)

-- The calls take as many heartbeats among 1,040 functions as among 40. Resolved again at each call, they
-- take more than four times as many.
#eval do
  let small ← moreCalls 40
  let large ← moreCalls 1040
  unless 0 < small && 2 * large < 3 * small do
    throw (IO.userError s!"160 calls took {small} heartbeats among 40 functions and {large} among 1040")

end MojoGrimoireTest.Check.CalleeScaling
