import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-! Storage across List construction, growth and mutation (#909). -/

namespace MojoGrimoireTest.Parse.ListCapacity

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

private def test (body : List String) : Option Outcome := do
  let src := ["def main():", "    var xs: List[Int] = [1, 2, 3]"] ++ body.map ("    " ++ ·)
  let p ← (parseSubset ("\n".intercalate src)).toOption
  pure (run p 10000)

#guard grownCapacity 0 1 == 1
#guard grownCapacity 3 3 == 3
#guard grownCapacity 3 4 == 6
#guard grownCapacity 3 8 == 8

#guard test ["xs.reserve(4)", "xs.reserve(-1)", "xs.append(4)",
    "print(xs.capacity(), xs.byte_length())", "xs.insert(1, 9)", "print(xs.capacity())",
    "xs.clear()", "print(len(xs), xs.capacity(), xs.byte_length())"] ==
  some (.finished ["4 32", "8", "0 8 0"])
#guard test ["xs.reserve(9)", "var a = xs.copy()", "var b = List[Int](xs)",
    "var c = xs^", "print(a.capacity(), b.capacity(), c.capacity(), a == b)"] ==
  some (.finished ["9 3 9 True"])
#guard test ["xs.reserve(7)", "var ys: List[List[Int]] = [xs^]", "ys.reserve(5)",
    "ys[0].append(4)", "print(ys.capacity(), ys[0].capacity(), ys[0])"] ==
  some (.finished ["5 7 [1, 2, 3, 4]"])
#guard test ["xs.capacity"] == some (.rejected ⟨"main", .unsupportedBoundMethod "capacity"⟩)
#guard test ["print(xs.reserve)"] == some (.rejected ⟨"main", .typeMismatch .unknown .unknown⟩)

end MojoGrimoireTest.Parse.ListCapacity
