import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.RefOrigins
import MojoGrimoireProofs.Soundness.RefPlaces
import MojoGrimoireProofs.Soundness.ScalarArgs
import MojoGrimoireProofs.Soundness.ScalarStore

/-!
Reads and writes through a reference to an `Int`. The examples feed the
binding that running `ref r = x` gives (`execRef_var`) to the facts of
`MojoGrimoire.Soundness.RefScalars`, so that their premises are those a run
meets. The programs pin what a write through a reference does. The outputs
and the rejection are the reference compiler's (1.3.0.dev2026111905).
-/

namespace MojoGrimoireTest.Soundness.RefScalars

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

/-- The variable `x`, an `Int` that the function owns, in the cell `0`. -/
private def plain : Binding := ⟨⟨0, []⟩, true, .int, false, none⟩

/-- The variables after `ref r = x`, as running it gives them. -/
private def withRef : Env := ("r", ⟨plain.ref, false, plain.ty, true, none⟩) :: [("x", plain)]

/-- Running `ref r = x` gives `withRef`. -/
example (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (execStmt prog fuel false [("x", plain)] (.refDecl "r" (.place (.var "x")))) m withRef :=
  execRef_var rfl prog fuel false "r" m

/-- The outcome of checking and running the source. -/
private def outcome (source : String) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · 1000)

/-- The class that the checker rejects the source with, if it parses and is
rejected. -/
private def rejection (source : String) : Option CheckError :=
  match outcome source with
  | some (.rejected r) => some r.error
  | _ => none

private def writes : String :=
  "def bump(mut n: Int):\n    n += 1\n\n\ndef main():\n    var x: Int = 0\n    ref r = x\n" ++
  "    r = 5\n    print(x, r)\n    r = r + 2\n    print(x, r)\n    var b: Bool = False\n" ++
  "    ref c = b\n    c = not c\n    print(b, c)\n    bump(r)\n    print(x, r)\n"

#guard outcome writes == some (.finished ["5 5", "7 7", "True True", "8 8"])

/-- The value changes the referent before it is written. -/
private def changedByValue : String :=
  "def set(mut n: Int) -> Int:\n    n = 7\n    return 1\n\n\ndef main():\n    var x: Int = 0\n" ++
  "    ref r = x\n    r = set(x) + r\n    print(x, r)\n"

#guard outcome changedByValue == some (.finished ["8 8"])

/-- A write through a reference to a variable with no value reads it first. -/
private def uninitialized : String :=
  "def main():\n    var x: Int\n    ref r = x\n    r = 5\n    print(x, r)\n"

#guard rejection uninitialized matches some (.uninitializedUse ..)

end MojoGrimoireTest.Soundness.RefScalars
