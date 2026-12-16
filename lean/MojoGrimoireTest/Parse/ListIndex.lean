import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-! The List search that raises on a miss (#1212). -/

namespace MojoGrimoireTest.Parse.ListIndex

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

private def test (body : List String) (raises := true) : Option Outcome := do
  let src := [if raises then "def main() raises:" else "def main():",
    "    var xs: List[Int] = [3, 1, 3, 2]"] ++ body.map ("    " ++ ·)
  let p ← (parseSubset ("\n".intercalate src)).toOption
  pure (run p 10000)

#guard test ["print(xs.index(3), xs.index(3, 1), xs.index(3, -2, None))"] ==
  some (.finished ["0 2 2"])
#guard test ["print(xs.index(3, -99, 99), xs.index(3, 1, -1))"] ==
  some (.finished ["0 2"])
#guard test ["print(xs.index(3, 0, print(42)))"] == some (.finished ["42", "0"])
#guard test ["print(1)", "print(xs.index(3, 1, 2))"] ==
  some (.failed (.raised "ValueError: Given element is not in list") ["1"])
#guard test ["try: print(xs.index(3, 4, 1))", "except e: print(e)"] false ==
  some (.finished ["ValueError: Given element is not in list"])
#guard test ["xs.index(3)"] false == some (.rejected ⟨"main", .raisingCall⟩)
#guard test ["xs.index"] == some (.rejected ⟨"main", .unsupportedBoundMethod "index"⟩)
#guard test ["print(xs.index)"] == some (.rejected ⟨"main", .typeMismatch .unknown .unknown⟩)
#guard test ["xs.index(True)"] false == some (.rejected ⟨"main", .typeMismatch .int .bool⟩)
#guard test ["ref List = xs.index(1)", "var a: Array[List[Bool], 1]"] ==
  some (.rejected ⟨"main", .valueAsType "List"⟩)
#guard test ["ref Array = xs.index(1)", "var a: Array[Bool, 1]"] ==
  some (.rejected ⟨"main", .valueAsType "Array"⟩)

end MojoGrimoireTest.Parse.ListIndex
