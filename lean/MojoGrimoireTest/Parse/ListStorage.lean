import MojoGrimoireTest.Parse.RangeProgram

/-! Private List storage (#1223). Invalid operations are compile-only
on the reference pin. Run them here to check the storage preconditions. -/

namespace MojoGrimoireTest.Parse.ListStorage

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

open RangeProgram (result)

private def test (body : List String) : Option Outcome :=
  result ("var xs: List[Int] = [1, 2, 3]" :: body)

#guard test ["ref n = xs._len", "n = 2", "print(xs, xs._len, xs.capacity())",
    "xs._realloc(2)", "xs._unchecked_grow(3, 5)", "print(xs, xs.capacity())",
    "xs._grow_amortized(9)", "print(xs._len, xs.capacity())"] ==
  some (.finished ["[1, 2] 2 3", "[1, 2, 5] 4", "3 9"])
#guard test ["xs._annotate_delete()", "xs._annotate_new()", "xs.reserve(6)",
    "xs._annotate_increase()", "xs._annotate_shrink(4)", "xs._annotate_increase(2)",
    "xs._annotate_shrink(5)", "print(xs, xs._len, xs.capacity())",
    "xs^._unsafe_assume_destroyed_and_deallocate()"] ==
  some (.finished ["[1, 2, 3] 3 6"])
#guard test ["ref ys = xs", "ys._len -= 1", "print(xs)"] == some (.finished ["[1, 2]"])
#guard test ["xs._len()"] == some (.rejected ⟨"main", .missingMethod .int "__call__"⟩)
#guard ["_realloc", "_grow_amortized", "_unchecked_grow", "_unsafe_assume_destroyed_and_deallocate",
    "_annotate_new", "_annotate_delete", "_annotate_increase", "_annotate_shrink"].all fun m =>
  test ["xs." ++ m] == some (.rejected ⟨"main", .unsupportedBoundMethod m⟩)

#guard ["xs._len = -1", "xs._len = 4", "xs._realloc(2)", "xs._realloc(-1)",
    "xs._grow_amortized(-1)", "xs._unchecked_grow(2, 1)", "xs._unchecked_grow(-1, 2)"].all fun op =>
  test [op] == some (.failed .indexOutOfBounds [])
#guard test ["xs.reserve(10)", "ref n = xs._len", "n += 1"] ==
  some (.failed .indexOutOfBounds [])
#guard test ["xs._unchecked_grow(1000000000, 0)"] == some (.failed .outOfFuel [])
#guard result ["var xs: List[List[Int]] = [[1]]", "xs^._unsafe_assume_destroyed_and_deallocate()"] ==
  some (.failed .indexOutOfBounds [])
#guard result ["var xs: List[List[Int]] = [[1]]", "xs.clear()",
    "xs^._unsafe_assume_destroyed_and_deallocate()"] == some (.finished [])

-- A prefix reference remains live. Using a removed slot fails even
-- though the reference originally came from a valid subscript.
#guard test ["ref r = xs[0]", "xs._len = 1", "print(r)"] == some (.finished ["1"])
#guard test ["ref r = xs[1]", "xs._len = 1", "print(r)"] == some (.failed .indexOutOfBounds [])
#guard test ["ref r = xs[1]", "ref n = xs._len", "n = 1", "r = 3"] ==
  some (.failed .indexOutOfBounds [])
#guard result ["var xs: List[List[Int]] = [[1], [3]]", "ref n = xs._len", "n = 1"] ==
  some (.failed .indexOutOfBounds [])
#guard result ["var xs: List[List[Int]] = [[1], [3]]", "trim(xs._len)"]
    ["def trim(mut n: Int):", "    n = 1"] == some (.failed .indexOutOfBounds [])
#guard result ["var xs: List[Array[Int, 2]] = [[1, 2], [3, 4]]", "ref n = xs._len",
    "n = 1", "print(xs)", "xs^._unsafe_assume_destroyed_and_deallocate()"] ==
  some (.finished ["[[1, 2]]"])
#guard result ["var xs: List[Int]", "xs._len = 0", "print(xs._len)"] ==
  some (.finished ["0"])

private def element : List String := ["@fieldwise_init", "struct S(Movable):", "    var x: Int",
  "    def __deinit__(deinit self):", "        print(self.x)"]

#guard result ["var xs: List[S] = [S(9)]", "xs^._unsafe_assume_destroyed_and_deallocate()"] element ==
  some (.failed .indexOutOfBounds [])
#guard result ["var xs: List[S] = [S(9)]", "xs._len = 0"] element ==
  some (.failed .indexOutOfBounds [])
#guard result ["var xs: List[S] = [S(9)]", "xs._realloc(9)", "print(xs.capacity())",
    "xs.clear()", "xs^._unsafe_assume_destroyed_and_deallocate()"] element ==
  some (.finished ["9", "9"])

end MojoGrimoireTest.Parse.ListStorage
