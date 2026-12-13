import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Empty literals in the argument pack of the built-in `print` (#1158).
The statement and the expression agree. Its operands are typed before
the pack, and a resolved `Int` fails its length constraint only when
instantiated.
-/

namespace MojoGrimoireTest.Parse.PrintEmpty

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def result (body : String) : Option Outcome :=
  (parseSubset ("def main():\n    " ++ body)).toOption.map (run · 100000)

private def both (args : String) (error : CheckError) (before := "") : Bool :=
  ["", "var r = "].all fun binding =>
    result (before ++ binding ++ "print(" ++ args ++ ")") == some (.rejected ⟨"main", error⟩)

private def unresolved := CheckError.typeMismatch .unknown .unknown

#guard both "[]" unresolved
#guard both "[], 2" unresolved
#guard both "2, []" unresolved
#guard both "[[]]" unresolved
#guard both "[[], [1]]" unresolved
#guard both "[[1], []]" unresolved
#guard both "[True, []]" unresolved
#guard both "[1, []]" (.noMatchingInit (.array .int 2))
#guard both "[1, [[]]]" (.noMatchingInit (.array .int 2))
#guard both "[[1], [[]]]" (.noMatchingInit (.array .int 1))
#guard both "[[1, 2], [1, []]]" (.noMatchingInit (.array .int 2))
#guard both "[[1], [1, []]]" unresolved
#guard both "[1, []], []" unresolved
#guard both "[1, [], True]" unresolved

#guard both "[True, [1, []]]" (.noMatchingInit .bool)
#guard both "[True, [1, []]], []" unresolved

-- Earlier errors in expressions and later errors in flow and instantiation.
#guard both "[[], zz]" (.unknownVariable "zz")
#guard both "[], zz" (.unknownVariable "zz")
#guard both "[1, []], zz" (.unknownVariable "zz")
#guard both "[[], [1 + True]]" (.noMatchingMethod "__add__")
#guard both "[x, []]" (.uninitializedUse (.var "x")) "var x: Int\n    "
#guard both "[x], []" unresolved "var x: List[Int] = [1]\n    "
#guard both "[x, []]" (.implicitCopy (.list .int)) "var x: List[Int] = [1]\n    "

-- Context can also supply a list type and make the empty literal valid.
#guard result "print([List[Int](), []])" == some (.finished ["[[], []]"])
#guard result "var r = print([List[Int](), []])" == some (.finished ["[[], []]"])
#guard result "var xs: List[Int] = [1]\n    print([xs^, []])" == some (.finished ["[[1], []]"])

-- A nested literal reads its elements before a sibling transfer moves them.
private def owner := "var x: List[Int] = [1]\n    "

-- The same contextual conversion works without an empty sibling (#760).
#guard result (owner ++ "print([x^, [x[0]]])") == some (.finished ["[[1], [1]]"])
#guard result (owner ++ "print([x^, [], [x[0]]])") == some (.finished ["[[1], [], [1]]"])
#guard result (owner ++ "print([x^, []], x[0] + 1)") == some (.finished ["[[1], []] 2"])
#guard both "[x^, []], x" (.uninitializedUse (.var "x")) owner
#guard both "x, [x^, []]" (.uninitializedUse (.var "x")) owner
#guard both "[x^, []], [a[0]]" (.uninitializedUse (.index (.var "x") (.int 0)))
  (owner ++ "ref a = x\n    ")
#guard both "[x^, [], x^]" (.argumentExclusivity (.var "x")) owner
#guard result (owner ++ "print([[x^, []]])\n    print(x)") ==
  some (.rejected ⟨"main", .uninitializedUse (.var "x")⟩)

#guard result "var u = []" == some (.rejected ⟨"main", .invalidType .unknown⟩)
#guard both "[1, True]" (.typeMismatch .int .bool)
#guard both "[]" (.missingMethod .int "__call__") "var print = 1\n    "

end MojoGrimoireTest.Parse.PrintEmpty
