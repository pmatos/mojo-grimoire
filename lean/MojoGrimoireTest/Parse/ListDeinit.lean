import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of an explicit `xs^.__deinit__()` of a list (#1222): it consumes `xs`
and destroys its elements, first first, before the next statement.
-/

namespace MojoGrimoireTest.Parse.ListDeinit

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct that prints its value when it is destroyed, a struct that holds
a list, and functions that destroy a list through each convention. -/
private def lib : List String := [
  "@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    def __deinit__(deinit self):", "        print(self.x)",
  "@fieldwise_init", "struct H(Movable):", "    var xs: List[Int]", "    var n: Int",
  "def owned(var xs: List[Int]):", "    xs^.__deinit__()",
  "def reset(mut xs: List[Int]):", "    xs^.__deinit__()", "    xs = [7]",
  ""]

/-- The program of `lib` whose `main` runs `body`. -/
private def inMain (body : List String) : List String :=
  lib ++ "def main():" :: body.map ("    " ++ ·)

/-- Whether `main`, running `body`, prints the lines `out`. -/
private def prints (body : List String) (out : List String) : Bool :=
  runLines (inMain body) == some (.finished out)

/-- Whether `main`, running `body`, is rejected with the error `e`. -/
private def rejects (body : List String) (e : CheckError) : Bool :=
  runLines (inMain body) == some (.rejected ⟨"main", e⟩)

/-- Whether the function `f` of the program whose lines are `ls` is rejected
with the error `e`. -/
private def rejectsIn (ls : List String) (f : Name) (e : CheckError) : Bool :=
  runLines (ls ++ ["def main():", "    pass"]) == some (.rejected ⟨f, e⟩)

private def ints : String := "var xs: List[Int] = [1]"

private def two : String := "var xs: List[S] = [S(1), S(2)]"

-- The elements are destroyed first first, at the call, and not again.
#guard prints [two, "print(10)", "xs^.__deinit__()", "print(11)", "var q = S(7)", "print(q.x)"]
  ["10", "1", "2", "11", "7", "7"]
#guard prints ["var xss: List[List[S]] = [[S(1)], [S(2)]]", "xss^.__deinit__()", "print(3)"]
  ["1", "2", "3"]
#guard prints [ints, "xs^.__deinit__()"] []
-- Assignment makes the variable usable again.
#guard prints [ints, "xs^.__deinit__()", "xs = [2]", "print(xs)"] ["[2]"]
#guard prints ["var k = 0", two, "while k < 2:", "    xs^.__deinit__()", "    xs = [S(k)]",
  "    k += 1", "print(len(xs))"] ["1", "2", "0", "1", "1"]
-- One branch may consume it, and the other path destroys it.
#guard prints ["var k = 1", two, "if k == 1:", "    xs^.__deinit__()", "print(9)"]
  ["1", "2", "9"]
#guard prints ["var k = 0", two, "if k == 1:", "    xs^.__deinit__()", "print(9)"]
  ["1", "2", "9"]
#guard prints [ints, "owned(xs^)", "print(1)"] ["1"]
#guard prints [ints, "reset(xs)", "print(xs)"] ["[7]"]
#guard prints ["var h = H([1], 2)", "h.xs^.__deinit__()", "h.xs = [3]", "print(h.xs, h.n)"]
  ["[3] 2"]

-- The list may not be used, or destroyed again, afterwards.
#guard rejects [ints, "xs^.__deinit__()", "print(len(xs))"] (.uninitializedUse (.var "xs"))
#guard rejects [ints, "xs^.__deinit__()", "xs^.__deinit__()"] (.uninitializedUse (.var "xs"))
#guard rejects ["var xs: List[Int]", "xs^.__deinit__()"] (.uninitializedUse (.var "xs"))
#guard rejects [ints, "var k = 0", "while k < 2:", "    xs^.__deinit__()", "    k += 1"]
  (.uninitializedUse (.var "xs"))
#guard rejects [ints, "ref r = xs[0]", "xs^.__deinit__()", "print(r)"]
  (.uninitializedUse (.index (.var "xs") (.int 0)))

-- A list that is not transferred would be copied, which a list cannot be
-- implicitly.
#guard rejects [ints, "xs.__deinit__()"] (.implicitCopy (.list .int))
#guard rejects [ints, "xs.__deinit__()", "print(xs)"] (.implicitCopy (.list .int))
#guard rejects ["var h = H([1], 2)", "h.xs.__deinit__()"] (.implicitCopy (.list .int))
#guard rejects ["var xss: List[List[Int]] = [[1]]", "xss[0].__deinit__()"]
  (.implicitCopy (.list .int))

-- A transfer out of a borrowed, referenced, or element place.
#guard rejectsIn ["def f(xs: List[Int]):", "    xs^.__deinit__()"] "f"
  (.transferFromBorrowed (.var "xs"))
#guard rejectsIn ["def f(mut xs: List[Int]):", "    xs^.__deinit__()"] "f"
  (.uninitializedAtExit "xs")
#guard rejects [ints, "ref r = xs", "r^.__deinit__()"] (.transferFromElement (.var "r"))
#guard rejects ["var xss: List[List[Int]] = [[1]]", "xss[0]^.__deinit__()"]
  (.transferFromElement (.index (.var "xss") (.int 0)))
#guard rejects ["var xss: List[List[Int]] = [[1]]", "xss[0]^.__deinit__(1)"]
  (.transferFromElement (.index (.var "xss") (.int 0)))

-- A field must be assigned again before its struct is used or dies.
#guard rejects ["var h = H([1], 2)", "h.xs^.__deinit__()", "print(h.n)"]
  (.partiallyDestroyed "h")
#guard rejects ["var h = H([1], 2)", "print(h.n)", "h.xs^.__deinit__()"]
  (.partiallyDestroyed "h")

-- It takes no argument, gives `None`, and needs a list subscripted by an
-- `Int`.
#guard rejects [ints, "xs^.__deinit__(1)"] (.arityMismatch "__deinit__" 0 1)
#guard rejects [ints, "xs.__deinit__(1)"] (.arityMismatch "__deinit__" 0 1)
#guard rejects ["var xs: List[Int]", "xs^.__deinit__(1)"] (.arityMismatch "__deinit__" 0 1)
#guard rejects [ints, "xs^.__deinit__(zz)"] (.unknownVariable "zz")
#guard rejects [ints, "print(xs^.__deinit__())"] (.notPrintable .noneType)
#guard rejects [ints, "var n: Int = xs^.__deinit__()"] (.typeMismatch .int .noneType)
#guard rejects ["var xss: List[List[Int]] = [[1]]", "xss[True]^.__deinit__()"]
  (.noMatchingMethod "__getitem__")

end MojoGrimoireTest.Parse.ListDeinit
