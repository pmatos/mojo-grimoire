import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
Calls in programs of scalar functions whatever the callee's name: `len`
with one argument, which runs the standard library's `len` when the
program declares no function of that name, and a function named like the
test of a struct by its `__bool__`, `S.__bool__`. Each covered program is
in the fragment `ScalarFunctions`, is source syntax, is accepted, and
elaborates to itself, so the soundness theorem covers it. The parsed
programs' outcomes and rejections are the reference compiler's. No
source text declares a function named `S.__bool__`, so that program is
built by hand, and its outcome is the model's alone.
-/

namespace MojoGrimoireTest.Soundness.CallNames

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- A program whose function is named like the test of a struct by its
`__bool__`. With no struct, the call is an ordinary call, as an operand
of `not`, `and` and `or` too. -/
private def boolNamed : Program :=
  { structs := [], funs := [
    ⟨"S.__bool__", [⟨.read, "x", .int⟩], .bool,
      [.ret (some (.binary .gt (.place (.var "x")) (.int 0)))], none⟩,
    ⟨"main", [], .noneType,
      [.print [.call "S.__bool__" [.int 1], .unary .not (.call "S.__bool__" [.int 0]),
        .binary .and (.call "S.__bool__" [.int 1]) (.call "S.__bool__" [.int 0]),
        .binary .or (.call "S.__bool__" [.int 0]) (.call "S.__bool__" [.int 2])]], none⟩] }

#guard coveredProgram boolNamed
#guard runMain (elabProgram boolNamed) 1000 matches .finished ["True True False True"]

end MojoGrimoireTest.Soundness.CallNames
