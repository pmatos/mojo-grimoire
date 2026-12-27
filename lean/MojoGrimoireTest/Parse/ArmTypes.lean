import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of conditional expressions whose arms differ in type, of arms that never run, and of
patterns that a setter takes a part of. Each expected outcome is the compiler's (the pinned nightly), as
`known*`, `lists`, `unpacked`, `static_arms` and `list_arms.cases.json` in `tests/sweep/` record it.
-/

namespace MojoGrimoireTest.Parse.ArmTypes

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses, checks and runs the program of `pre` and a `main` with the lines `body`; a syntax error gives `none`. -/
private def runMain (body : List String) (pre : List String := []) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ ["def main() raises:"] ++ body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether the program with the lines `body` in `main` is rejected with an error that `is` accepts. -/
private def rejects (body : List String) (is : CheckError → Bool) : Bool :=
  match parse ("\n".intercalate (["def main() raises:"] ++ body.map ("    " ++ ·))) with
  | .ok prog => match checkProgram prog with
    | .error e => is e.2
    | .ok _ => false
  | .error _ => false

-- A number made from a text in an arm that never runs has no initializer to choose.
#guard rejects ["var x = Int(\"1\") if False else 0"] (· matches .ambiguousCall _)
#guard rejects ["var x = 0 if 2 > 1 else 1 + Int(\"1\")"] (· matches .ambiguousCall _)
#guard runMain ["print(Int(\"1\") if True else 0)"] == some (.finished ["1"])
-- A list literal makes no value of the other arm's type.
#guard rejects ["var c = True", "var x = \"a\" if c else [1]"] (· matches .noMatchingInit _)
-- `None` lies in no memory.
#guard rejects ["ref r = None"] (· matches .escapingReference _)
-- A `StaticString` beside a view of a text, and a list beside a variable that shows it.
#guard runMain ["var s: String = \" ab \"", "var k: StaticString = \"k\"", "var c = len(s.split()) > 1",
    "print(k if c else s.strip(), s.strip() if c else k)"] == some (.finished ["ab k"])
#guard runMain ["var l: List[Int] = [10, 11]", "var s = Span(l)", "var c = len(l) > 5", "print((s if c else l)[1])"] ==
  some (.finished ["11"])
-- The literal takes the type of what the getter gives.
#guard runMain ["var s = S()", "var x: UInt8", "x, s[1] = 3, 4", "print(x, s[0])"]
    ["struct S:", "    var v: UInt32", "    def __init__(out self): self.v = 0",
     "    def __getitem__(self, i: Int) -> UInt32: return self.v",
     "    def __setitem__(mut self, i: Int, value: UInt32): self.v = value + UInt32(i)"] ==
  some (.finished ["3 5"])

end MojoGrimoireTest.Parse.ArmTypes
