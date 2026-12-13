import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the methods of `List` beyond `append`, `pop` and `copy` (#427):
`extend`, `insert`, `clear`, `reverse`, `__len__`, `__bool__`, `count`,
`__contains__`, `__getitem__` and `unsafe_get`. The latter follows the pin's checked
build when an index is out of range (#910).
-/

namespace MojoGrimoireTest.Parse.ListMethods

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`; a syntax error gives
`none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def inMain (body : List String) : List String := "def main():" :: body.map ("    " ++ ·)

private def prints (body : List String) (out : List String) : Bool :=
  runLines (inMain body) == some (.finished out)

/-- Whether `main`, whose body is `body`, is rejected with an error that
`kind` accepts. -/
private def rejects (body : List String) (kind : CheckError → Bool) : Bool :=
  match runLines (inMain body) with
  | some (.rejected ⟨"main", e⟩) => kind e
  | _ => false

private def ints : String := "var xs: List[Int] = [1, 2, 3]"

-- `insert` puts its element before the one at its index, which may be the
-- length; any other index fails when the call runs, a negative one too.
#guard prints [ints, "xs.insert(0, 5)", "print(len(xs), xs[0])"] ["4 5"]
#guard prints [ints, "xs.insert(3, 4)", "print(len(xs), xs[3])"] ["4 4"]
#guard prints ["var xs: List[Int] = []", "xs.insert(0, 1)", "xs.insert(len(xs), 2)", "print(xs[0], xs[1])"]
  ["1 2"]
#guard runLines (inMain [ints, "print(\"before\")", "xs.insert(-1, 4)", "print(len(xs))"]) ==
  some (.failed .indexOutOfBounds ["before"])
#guard runLines (inMain [ints, "xs.insert(4, 4)"]) == some (.failed .indexOutOfBounds [])

-- Its element may come from the list: `pop` runs first.
#guard prints ["var xs: List[Int] = [1, 2, 3]", "var ys: List[Int] = [7]", "ys.insert(0, xs.pop())",
  "print(len(xs), ys[0], ys[1])"] ["2 3 7"]

-- `clear` empties the list, which stays usable; `reverse` reverses it.
#guard prints [ints, "xs.clear()", "xs.clear()", "xs.append(3)", "print(len(xs), xs[0])"] ["1 3"]
#guard prints [ints, "xs.reverse()", "print(xs[0], xs[2])"] ["3 1"]
#guard prints ["var xs: List[Int] = []", "xs.reverse()", "print(len(xs))"] ["0"]

-- `__len__`, `__bool__`, `count` and `__contains__` read the list.
#guard prints [ints, "print(xs.__len__() + xs.count(1), xs.__bool__())"] ["4 True"]
#guard prints ["var xs: List[Int] = []", "print(xs.__len__() - 1, xs.count(0), xs.__contains__(0), xs.__bool__())"]
  ["-1 0 False False"]
#guard prints ["var xs: List[Int] = [4, 2]", "print(xs.count(2 * 2), xs.count(-2 + 4), xs.__contains__(3))"]
  ["1 1 False"]
#guard prints ["var xs: List[Bool] = [True, False]", "xs.insert(1, True)",
  "print(xs.count(True), xs.__contains__(False), xs.__getitem__(1))", "xs.reverse()", "print(xs[0], xs[2])"]
  ["2 True True", "False True"]
#guard prints ["var xs: List[List[Int]] = []", "xs.insert(0, [])", "xs.insert(1, [1, 2])",
  "print(len(xs), len(xs[0]), xs[1][1], xs.count([]), xs.__contains__([1, 2]))"] ["2 0 2 1 True"]

-- `__getitem__` with one argument is the subscript.
#guard prints [ints, "var i = 1", "print(xs.__getitem__(i), xs.__getitem__(i - 1) + xs.__len__())"] ["2 4"]
#guard runLines (inMain [ints, "print(\"before\")", "print(xs.__getitem__(5))"]) ==
  some (.failed .indexOutOfBounds ["before"])
#guard rejects [ints, "print(xs.__getitem__(-1))"] (· matches .negativeIndex _)
#guard rejects [ints, "print(xs.__getitem__(True))"] (· matches .noMatchingMethod _)
#guard rejects [ints, "print(xs.__getitem__())"] (· matches .noMatchingMethod _)
#guard rejects [ints, "print(xs.__getitem__(1, 2))"] (· matches .noMatchingMethod _)

-- A constant below zero still names an element through `unsafe_get`
-- (#998). The checked build fails at run time, even for an unused
-- reference. The ordinary subscript and named getter reject it earlier.
#guard runLines (inMain [ints, "ref r = xs.unsafe_get(-1)", "print(7)"]) ==
  some (.failed .indexOutOfBounds [])
-- The index 2^64 - 1 narrows to -1.
#guard runLines (inMain [ints, "ref r = xs.unsafe_get(18446744073709551615)", "print(7)"]) ==
  some (.failed .indexOutOfBounds [])
#guard runLines (inMain [ints, "ref r = xs.unsafe_get([[1 - 2]])", "r = 8"]) ==
  some (.failed .indexOutOfBounds [])
#guard runLines (["def inc(mut x: Int):", "    x += 1"] ++
  inMain [ints, "inc(xs.unsafe_get(-1))"]) == some (.failed .indexOutOfBounds [])
#guard match runLines (["@fieldwise_init", "struct S(Copyable, Movable):", "    var x: Int"] ++
    inMain ["var xs: List[S] = [S(1)]", "var y = xs.unsafe_get(-1)", "print(y.x)"]) with
  | some (.rejected ⟨"main", .implicitCopy ..⟩) => true
  | _ => false
#guard rejects [ints, "print(xs[-1])"] (· matches .negativeIndex _)
#guard runLines (inMain [ints, "print(1)", "print(xs.unsafe_get(-1))"]) ==
  some (.failed .indexOutOfBounds ["1"])
#guard prints [ints, "ref r = xs.unsafe_get([[2 - 1]])", "r = 8", "print(xs[1])"] ["8"]

-- Misfits.
#guard rejects [ints, "xs.clear(1)"] (· matches .arityMismatch "clear" 0 1)
#guard rejects [ints, "print(xs.__len__(1))"] (· matches .arityMismatch "__len__" 0 1)
#guard rejects [ints, "print(xs.count())"] (· matches .arityMismatch "count" 1 0)
#guard rejects [ints, "xs.insert(1)"] (· matches .arityMismatch "insert" 2 1)
#guard rejects [ints, "print(xs.count(True))"] (· matches .typeMismatch ..)
#guard rejects [ints, "xs.insert(True, 1)"] (· matches .typeMismatch ..)
#guard rejects [ints, "var ys = xs^", "print(xs.count(1))"] (· matches .uninitializedUse _)

-- A read-only list can be read, not changed.
#guard runLines ["def f(xs: List[Int]):", "    print(xs.__len__(), xs.count(1), xs.__contains__(1), xs.__bool__())",
  "def main():", "    var xs: List[Int] = [1]", "    f(xs)"] == some (.finished ["1 1 True True"])
#guard match runLines ["def f(xs: List[Int]):", "    xs.clear()", "def main():", "    var xs: List[Int] = [1]",
    "    f(xs)"] with
  | some (.rejected ⟨"f", .immutablePlace ..⟩) => true
  | _ => false

-- `clear` destroys the elements in order; `insert` takes its element.
private def s : List String := ["@fieldwise_init", "struct S(Movable):", "    var x: Int",
  "    def __del__(deinit self):", "        print(\"del\", self.x)"]
#guard runLines (s ++ inMain ["var xs: List[S] = [S(1), S(2)]", "xs.reverse()", "xs.clear()",
  "xs.insert(0, S(5))", "print(\"mid\", xs.__len__())", "xs.reverse()", "print(\"end\", xs[0].x)"]) ==
  some (.finished ["del 2", "del 1", "mid 1", "end 5", "del 5"])
#guard runLines (s ++ inMain ["var xs: List[S] = [S(1), S(2)]", "var s = S(3)", "xs.insert(0, s^)",
  "print(\"after\", len(xs))"]) == some (.finished ["del 3", "del 1", "del 2", "after 3"])

-- The element that `count` and `__contains__` take `read` borrows a
-- transfer, which leaves its variable usable; `insert` moves one.
#guard prints ["var ls: List[List[Int]] = [[1], [2]]", "var ys: List[Int] = [2]",
  "print(ls.count(ys^), ls.__contains__(ys^))", "print(len(ys))"] ["1 True", "1"]
#guard prints ["var ls: List[List[Int]] = [[1], [2]]", "var ys: List[Int] = [3]", "ls.insert(0, ys^)",
  "print(len(ls), ls[0][0])"] ["3 3"]

-- The list overload moves the elements. A copy doubles the list.
#guard prints [ints, "xs.extend([4, 5])", "xs.extend([])", "print(len(xs), xs[4])"] ["5 5"]
#guard prints [ints, "xs.extend(xs.copy())", "print(len(xs), xs[4])"] ["6 2"]
#guard rejects [ints, "xs.extend(xs)"] (· matches .implicitCopy (.list .int))
#guard rejects [ints, "xs.extend(xs^)"] (· matches .argumentExclusivity _)
#guard runLines (s ++ inMain ["var xs: List[S] = [S(1)]", "var ys: List[S] = [S(2), S(3)]",
  "xs.extend(ys^)", "print(len(xs), xs[1].x, xs[2].x)"]) ==
  some (.finished ["3 2 3", "del 1", "del 2", "del 3"])

-- The span borrows the array and copies its elements. They must be copyable.
#guard prints [ints, "var a = [4, 5]", "xs.extend(a^)", "a[0] = 7", "print(xs[3], a[0])"] ["4 7"]
#guard runLines (s ++ inMain ["var xs: List[S] = [S(1)]", "var a = [S(2), S(3)]", "xs.extend(a)"]) ==
  some (.rejected ⟨"main", .noMatchingMethod "extend"⟩)

-- The scalar overload takes one Int. All misfits use the source name.
#guard prints [ints, "xs.extend(7)", "xs.extend(xs[0])", "print(len(xs), xs[3], xs[4])"] ["5 7 1"]
#guard rejects [ints, "xs.extend(True)"] (· matches .noMatchingMethod "extend")
#guard rejects [ints, "var a = [True]", "xs.extend(a)"] (· matches .noMatchingMethod "extend")
#guard rejects [ints, "xs.extend([True])"] (· matches .noMatchingMethod "extend")
#guard rejects [ints, "xs.extend()"] (· matches .noMatchingMethod "extend")
#guard rejects [ints, "xs.extend([1], [2])"] (· matches .noMatchingMethod "extend")
#guard runLines ["def f(xs: List[Int]):", "    xs.extend(2)", "def main():", "    var xs: List[Int] = [1]",
    "    f(xs)"] == some (.rejected ⟨"f", .noMatchingMethod "extend"⟩)

end MojoGrimoireTest.Parse.ListMethods
