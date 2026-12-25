import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of an explicit `xs.__init__(…)` of a list (#1222): it gives a new
list, as `List[T](…)` does, and leaves `xs` as it is.
-/

namespace MojoGrimoireTest.Parse.ListInit

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct that prints its value when it is destroyed, a struct that
cannot be copied, one that holds lists, and functions of lists. -/
private def lib : List String := [
  "@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    def __deinit__(deinit self):", "        print(self.x)",
  "@fieldwise_init", "struct P(Movable):", "    var x: Int",
  "@fieldwise_init", "struct H(Movable):", "    var xs: List[Int]", "    var s: S",
  "def make() -> List[Int]:", "    print(20)", "    return [9]",
  "def idx() -> Int:", "    print(30)", "    return 0",
  "def nothing():", "    pass",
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

private def ints : String := "var xs: List[Int] = [1, 2]"

private def noMethod : CheckError := .noMatchingMethod "__init__"

private def noRange : CheckError := .noMatchingInit (.list .int)

/-- Whether `xs.__init__(arg)` of a list of `Int` is rejected with `e`, and
so is not the unmatched receiver of a method (`invalidSelf`). -/
private def argRejects (arg : String) (e : CheckError) : Bool :=
  rejects [ints, "_ = xs.__init__(" ++ arg ++ ")"] e

/-- Whether `xs.__init__(arg)` of a list of `Int` gives a list that prints
as `out`, and leaves `xs` as it was. -/
private def gives (arg out : String) : Bool :=
  prints [ints, "var ys = xs.__init__(" ++ arg ++ ")", "print(ys)", "print(xs)"] [out, "[1, 2]"]

#guard gives "" "[]"
#guard gives "[4, 5]" "[4, 5]"
#guard gives "[4]" "[4]"
#guard gives "xs" "[1, 2]"
#guard gives "xs^" "[1, 2]"
#guard gives "xs.copy()" "[1, 2]"
#guard prints [ints, "print(xs.__init__(make()))"] ["20", "[9]"]
#guard gives "range(3)" "[0, 1, 2]"
#guard gives "range(1, 3)" "[1, 2]"
#guard gives "range(5, 0, -2)" "[5, 3, 1]"
#guard gives "range([2])" "[0, 1]"
#guard gives "range(-1)" "[]"
#guard gives "range(len(xs))" "[0, 1]"
#guard prints ["var a: Array[Int, 2] = [7, 8]", "var xs: List[Int]", "print(xs.__init__(a))"]
  ["[7, 8]"]
#guard prints [ints, "xs = xs.__init__()", "print(xs)"] ["[]"]
#guard prints [ints, "xs = xs.__init__(xs)", "print(xs)"] ["[1, 2]"]
#guard prints [ints, "xs^.__deinit__()", "xs = xs.__init__([3])", "print(xs)"] ["[3]"]
#guard prints [ints, "print(len(xs.__init__()), len(xs))"] ["0 2"]
#guard prints ["var xss: List[List[Int]] = [[1]]", "print(xss.__init__(xss))"] ["[[1]]"]

-- A receiver with no subscript or transfer is not used: it may be
-- uninitialized, moved or destroyed.
#guard prints ["var xs: List[Int]", "print(xs.__init__())"] ["[]"]
#guard prints [ints, "var zs = xs^", "print(xs.__init__(), zs)"] ["[] [1, 2]"]
#guard prints [ints, "xs^.__deinit__()", "print(xs.__init__())"] ["[]"]
#guard rejects ["var xs: List[Int]", "var ys = xs.__init__()", "print(len(xs))"]
  (.uninitializedUse (.var "xs"))
#guard rejects [ints, "xs^.__deinit__()", "_ = xs.__init__()", "print(len(xs))"]
  (.uninitializedUse (.var "xs"))

-- A transferred or subscripted receiver is evaluated, and not consumed.
#guard rejects ["var xs: List[Int]", "_ = xs^.__init__()"] (.uninitializedUse (.var "xs"))
#guard prints [ints, "print(xs^.__init__(), xs)"] ["[] [1, 2]"]
#guard rejects ["var xss: List[List[Int]] = [[1]]", "_ = xss[0]^.__init__()"]
  (.transferFromElement (.index (.var "xss") (.int 0)))
#guard runLines ["def f(xs: List[Int]):", "    _ = xs^.__init__()", "def main():", "    pass"] ==
  some (.rejected ⟨"f", .transferFromBorrowed (.var "xs")⟩)
#guard prints ["var xss: List[List[Int]] = [[1]]", "print(xss[idx()].__init__(range(2)))"]
  ["30", "[0, 1]"]
#guard runLines (inMain ["var xss: List[List[Int]] = [[1]]", "_ = xss[5].__init__()"]) matches
  some (.failed .indexOutOfBounds _)

-- The receiver's mention is no use: a list dies after its last other use,
-- and a struct whose field is named loses nothing until then.
#guard prints ["var xs: List[S] = [S(1)]", "print(10)", "var n = xs.__init__()", "print(11)"]
  ["1", "10", "11"]
#guard prints ["var xs: List[S] = [S(5)]", "print(10)", "var n = xs^.__init__()", "print(11)"]
  ["10", "5", "11"]
#guard prints ["var h = H([1], S(3))", "print(10)", "var n = h.xs.__init__()", "print(11)"]
  ["3", "10", "11"]
#guard prints ["var xss: List[List[S]] = [[S(4)]]", "print(10)", "var n = xss[0].__init__()",
  "print(11)"] ["10", "4", "11"]

-- An argument that fits no initializer is no matching method.
#guard argRejects "5" noMethod
#guard argRejects "True" noMethod
#guard argRejects "1, 2" noMethod
#guard argRejects "[]" noMethod
#guard argRejects "[True]" noMethod
#guard argRejects "[1, True]" noMethod
#guard argRejects "[[1], [2]]" noMethod
#guard argRejects "[[]]" noMethod
#guard argRejects "nothing()" noMethod
#guard argRejects "[nothing()]" noMethod
#guard rejects [ints, "var bs: List[Bool] = [True]", "_ = xs.__init__(bs)"] noMethod
#guard rejects ["var ps: List[P] = [P(1)]", "_ = ps.__init__(ps)"] noMethod
#guard rejects ["var a: Array[Int, 6] = [1, 2, 3, 4, 5, 6]", "var y: Int", "var xs: List[Int]",
  "_ = xs.__init__(a[5], 1)"] noMethod
#guard rejects ["var y: Int", "var xs: List[Int]", "_ = xs.__init__(y, y)"] noMethod

-- `range` resolves, and the list takes no such range.
#guard argRejects "range(True)" noMethod
#guard argRejects "range(True, True)" noMethod
#guard argRejects "range(True, 2)" noMethod
#guard argRejects "range(True, 2, 3)" noMethod
#guard argRejects "range(True, -1)" noMethod
#guard argRejects "range(True, 1 + 1)" noMethod
#guard argRejects "range(True, [1])" noMethod
#guard argRejects "range(True, [])" noMethod
#guard argRejects "range(True, 2, [])" noMethod
#guard argRejects "range([True])" noMethod
#guard argRejects "range([True], 1)" noMethod
#guard argRejects "range([True, False])" noMethod
#guard argRejects "range([[True]])" noMethod
#guard rejects ["var b = True", "var xs: List[Int]", "_ = xs.__init__(range(b, 2))"] noMethod
#guard rejects ["var bs: List[Bool]", "_ = bs.__init__(range(2))"]
  (.noMatchingMethod "__init__")

-- No form of `range` takes these.
#guard argRejects "range()" noRange
#guard argRejects "range(1, 2, 3, 4)" noRange
#guard argRejects "range(1, True)" noRange
#guard argRejects "range(1, 2, True)" noRange
#guard argRejects "range(xs)" noRange
#guard argRejects "range(1, xs)" noRange
#guard argRejects "range(True, xs)" noRange
#guard argRejects "range([])" noRange
#guard argRejects "range([], 1)" noRange
#guard argRejects "range([1], True)" noRange
#guard argRejects "range(1, [True])" noRange
#guard argRejects "range([True], xs)" noRange
#guard rejects ["var i = 1", "var xs: List[Int]", "_ = xs.__init__(range(True, i))"] noRange
#guard rejects ["var b = True", "var i = 1", "var xs: List[Int]", "_ = xs.__init__(range(b, i))"]
  noRange
#guard rejects ["var y: Int", "var xs: List[Int]", "_ = xs.__init__(range(y, True))"] noRange
#guard rejects ["var bs: List[Bool]", "_ = bs.__init__(range(1, 2, 3, 4))"]
  (.noMatchingInit (.list .bool))
-- A nested construction keeps its own class.
#guard argRejects "List[Int](True)" noRange

-- The receiver is typed, then the argument, then the match, then flow.
#guard rejects ["var xss: List[List[Int]] = [[1]]", "_ = xss[True].__init__(zz)"]
  (.noMatchingMethod "__getitem__")
#guard rejects ["var xss: List[List[Int]] = [[1]]", "_ = xss[-1].__init__(zz)"]
  (.unknownVariable "zz")
#guard rejects ["var xss: List[List[Int]] = [[1]]", "var i: Int", "_ = xss[i].__init__(5)"] noMethod
#guard rejects ["var xss: List[List[Int]] = [[1]]", "var i: Int", "var y: Int",
  "_ = xss[i].__init__(range(y))"] (.uninitializedUse (.var "i"))
#guard rejects ["var xss: List[List[Int]] = [[1]]", "_ = xss[-1].__init__(5)"] noMethod
#guard rejects ["var xs: List[Int]", "_ = xs.__init__(5)"] noMethod

-- The inner range fits no outer range, nor does a string literal (#238).
#guard argRejects "range(range(1))" noRange
#guard argRejects "range(\"a\")" noRange
#guard argRejects "\"a\"" noMethod
#guard argRejects "[\"a\"]" noMethod

/-- Whether `main`, running `body`, is rejected for an assignment to the member `m`. -/
private def assignsMember (body : List String) (m : Name) : Bool :=
  match runLines (inMain body) with
  | some (.rejected ⟨_, .immutablePlace (.field _ n)⟩) => n == m
  | _ => false

-- Neither name is a field, so neither may be assigned.
#guard ["__init__", "__deinit__"].all fun m =>
  assignsMember [ints, "xs." ++ m ++ " = 1"] m &&
  assignsMember [ints, "xs." ++ m ++ " = zz"] m &&
  assignsMember ["var xs: List[Int]", "xs." ++ m ++ " = 1"] m &&
  assignsMember ["var xss: List[List[Int]] = [[1]]", "xss[0]." ++ m ++ " = 1"] m &&
  rejects ["var xss: List[List[Int]] = [[1]]", "xss[True]." ++ m ++ " = 1"]
    (.noMatchingMethod "__getitem__")
#guard rejects [ints, "xs.__foo__ = 1"] (.unknownAttribute "List" "__foo__")

-- Unknown names, and receivers that are no list, are as before.
#guard rejects [ints, "xs.__foo__()"] (.unknownAttribute "List" "__foo__")
#guard rejects ["var n = 1", "n.__foo__()"] (.unknownAttribute "Int" "__foo__")

end MojoGrimoireTest.Parse.ListInit
