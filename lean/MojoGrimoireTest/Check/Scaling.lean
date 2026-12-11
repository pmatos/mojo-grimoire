import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Tests of the cost of checking a program whose bodies call many functions
and methods (#880). A body that calls a function or a method resolves its
signature there (#231), from the structs that the declarations resolve in
their order (`resolvedInOrder`), which the program fixes: it is found once
per pass over the program, not again at each call. So a program of twice the
declarations, each body making the same number of calls, costs about
twice the work, where finding the list again at each call costs about
four times. Inference, which resolves the method that an operator on a
struct calls (`MojoGrimoire.Parse.chooseBinary`), finds it once per
program too. The work is counted in heartbeats, the allocations that Lean
counts, which do not depend on the load of the machine.
-/

namespace MojoGrimoireTest.Check.Scaling

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The source of a program of `n` structs, each with a method `get` and
an operator `+`, and `n` functions, each of whose bodies calls an earlier
function, `get` and `+` four times each. -/
private def source (n : Nat) : String :=
  let structs := (List.range n).map fun i =>
    s!"@fieldwise_init\nstruct S{i}(ImplicitlyCopyable, Movable):\n    var v: Int\n\n" ++
    s!"    def get(self) -> Int:\n        return self.v\n\n" ++
    s!"    def __add__(self, o: Self) -> Int:\n        return self.v + o.v\n"
  let call (i j : Nat) : String :=
    if j % 3 == 0 && i > 0 then s!"    t = t + f{(i + j) % i}(t)\n"
    else if j % 3 == 1 then "    t = t + (s + s)\n"
    else "    t = t + s.get()\n"
  let funs := (List.range n).map fun i =>
    s!"def f{i}(x: Int) -> Int:\n    var s = S{i}(x)\n    var t = 0\n" ++
    String.join ((List.range 12).map (call i)) ++ "    return t\n"
  "\n".intercalate (structs ++ funs) ++ "\ndef main():\n    print(f0(1))\n"

/-- The heartbeats that `work` takes on `input`. The result is checked
before the second count, so that the work happens between the two. -/
private def cost {α : Type} (work : α → Nat) (input : α) : IO Nat := do
  let start ← IO.getNumHeartbeats
  let size := work input
  if size == 0 then throw (IO.userError "the work failed")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

/-- The program that `source n` parses to; fails when it does not parse. -/
private def program (n : Nat) : IO Program :=
  match parse (source n) with
  | .ok prog => pure prog
  | .error _ => throw (IO.userError s!"the program of {n} declarations does not parse")

/-- One when the checker accepts `prog`, zero when it rejects it. -/
private def checked (prog : Program) : Nat :=
  match checkProgram prog with
  | .ok _ => 1
  | .error _ => 0

/-- The number of functions of the program that `src` parses to, zero
when it does not parse. -/
private def parsed (src : String) : Nat :=
  match parse src with
  | .ok prog => prog.funs.length
  | .error _ => 0

/-- Fails unless `work` on the input of size `2 * n` costs less than five
halves of what it costs on that of size `n`: twice is linear, four times
quadratic. A first, discarded count takes the one-time cost of starting
the work. -/
private def linear {α : Type} (name : String) (input : Nat → IO α) (work : α → Nat) (n : Nat) :
    IO Unit := do
  let small ← input n
  let large ← input (2 * n)
  let _ ← cost work small
  let c₁ ← cost work small
  let c₂ ← cost work large
  unless 2 * c₂ < 5 * c₁ do
    throw (IO.userError s!"{name}: {n} took {c₁} heartbeats, {2 * n} took {c₂}")

#eval linear "check" program checked 40

#eval linear "parse" (fun n => pure (source n)) parsed 80

end MojoGrimoireTest.Check.Scaling
