import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a literal `[e]` of one `Int` element where an `Int` is expected
(#103). Mojo's `Int` is `SIMD[DType.int, 1]`, whose `__list_literal__`
initializer takes the elements, so such a literal is the value of `e`.
A literal of any other length is rejected in every position: Mojo 1.2.0
accepted it, a compiler bug that the pinned nightly fixes (#122, D-0005,
#154). So is one whose elements are not all `Int`s, by the class of its
position (#153).
-/

namespace MojoGrimoireTest.Parse.IntLiteral

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`; a syntax error gives
`none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The body of `main` once the program whose lines are `ls` is parsed. -/
private def mainBody (ls : List String) : Option (List Stmt) :=
  match parse ("\n".intercalate ls) with
  | .ok prog => (prog.funs.find? (·.name == "main")).map (·.body)
  | .error _ => none

/-- Functions that take and give an `Int` by each convention, a struct
built field by field and one with an `__init__` and a method. -/
private def lib : List String := [
  "def rd(x: Int) -> Int:", "    return x",
  "def own(var x: Int) -> Int:", "    return x",
  "def rf(ref x: Int) -> Int:", "    return x",
  "def bump(mut x: Int):", "    x += 1",
  "def seven() -> Int:", "    return [7]",
  "def loud(n: Int) -> Int:", "    print(\"loud\", n)", "    return n",
  "def inc(mut x: Int) -> Int:", "    x += 10", "    return 0",
  "def two(a: Int, b: Int) -> Int:", "    return a * 100 + b",
  "@fieldwise_init", "struct D(Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
  "def eat(var d: D) -> Int:", "    return 5",
  "def pick(ref a: Int) -> ref [a] Int:", "    return a",
  "def both(ref a: Int, b: Int) -> Int:", "    return a + b",
  "@fieldwise_init", "struct S(Movable):", "    var a: Int", "    var b: Bool",
  "struct Q(Movable):", "    var a: Int",
  "    def __init__(out self, a: Int):", "        self.a = a",
  "    def get(self, k: Int) -> Int:", "        return self.a + k",
  ""]

/-- The program of `lib` whose `main` declares `x`, `xs` and `arr`, then
runs `body`. -/
private def inMain (body : List String) : List String :=
  lib ++ "def main():" :: (["var x = 1", "var xs: List[Int] = [5, 6]",
    "var arr: Array[Int, 2] = [5, 6]"] ++ body).map ("    " ++ ·)

/-- Whether `main`, running `body`, prints the lines `out`. -/
private def prints (body : List String) (out : List String) : Bool :=
  runLines (inMain body) == some (.finished out)

/-- Whether `main`, running `body`, is rejected with the error `e`. -/
private def rejects (body : List String) (e : CheckError) : Bool :=
  runLines (inMain body) == some (.rejected ⟨"main", e⟩)

-- Inference types the literal `Int`.
#guard mainBody ["def main():", "    var y: Int = [1]"] ==
  some [.decl "y" .int (some (.list .int [.int 1]))]
#guard mainBody ["def main():", "    var y: Int = [[1]]"] ==
  some [.decl "y" .int (some (.list .int [.list .int [.int 1]]))]

-- A literal that reads a place or calls is replaced by its element, which
-- Mojo reads as that operand.
#guard mainBody ["def main():", "    var x = 1", "    var y: Int = [[x]]"] ==
  some [.decl "x" .int (some (.int 1)), .decl "y" .int (some (.place (.var "x")))]
-- One that holds an element of a list stays, so that it copies the
-- element when its operation loads its operands (#1582).
#guard (mainBody ["def main():", "    var xs: List[Int] = [1]", "    var y: Int = [xs[0]]"]).bind
    (·[1]?) == some (.decl "y" .int (some (.list .int [.place (.index (.var "xs") (.int 0))])))

-- Declared, assigned, returned, nested, and of any `Int` expression.
#guard prints ["var y: Int = [1]", "print(y)"] ["1"]
#guard prints ["var y: Int = [[[2]]]", "print(y)"] ["2"]
#guard prints ["var y: Int = [x + 2]", "y = [y * 2]", "print(y)"] ["6"]
#guard prints ["print(seven())"] ["7"]
#guard prints ["var y: Int = [loud(3)]", "print(y)"] ["loud 3", "3"]
#guard prints ["var y: Int = [x^]", "print(x, y)"] ["1 1"]
-- Passed to a parameter of any convention but `mut`, and to an initializer
-- or a method.
#guard prints ["print(rd([4]), own([5]), rf([6]))"] ["4 5 6"]
#guard prints ["var s = S([4], True)", "s.a = [9]", "print(s.a)"] ["9"]
#guard prints ["var q = Q([3])", "print(q.get([4]))"] ["7"]
#guard prints ["xs.append([7])", "xs[0] = [8]", "print(xs.pop([0]))", "print(xs)"]
  ["8", "[6, 7]"]
-- An element of a literal of `Int`s, a list or an array.
#guard prints ["var ys: List[Int] = [[1], [2]]", "print(ys)"] ["[1, 2]"]
#guard prints ["var ys: Array[Int, 2] = [[1], 2]", "print(ys)"] ["[1, 2]"]
#guard prints ["var ys: List[List[Int]] = [[[1]]]", "print(ys)"] ["[[1]]"]
-- An index.
#guard prints ["print(xs[[1]], arr[[0]])"] ["6 5"]
-- Either operand of an operator other than `and` and `or` whose other
-- operand is an `Int`.
#guard prints ["print(x + [2], x - [1], x * [3], x // [2], x % [2])"] ["3 0 3 0 1"]
#guard prints ["print(x == [1], x != [1], x < [2], x <= [0], x > [0], x >= [2])"]
  ["True False True False True False"]
#guard prints ["print([2] + x, [2] - x, [3] * x, [7] // x, [7] % x)"] ["3 1 3 7 0"]
#guard prints ["x += [3]", "print(x)"] ["4"]
#guard prints ["print(1 + [2], [5] - 2, len(xs) + [1])"] ["3 3 3"]
#guard prints ["print([2] < x, [2] <= x, [2] > x, [2] >= x, [2] == x, [2] != x)"]
  ["False False True True False True"]
#guard prints ["print([2] < 3, [[2]] == x, [x * 2] >= x)"] ["True False True"]

-- A place in the literal is read, re-checked and destroyed once every operand
-- of the operation is evaluated, as the place alone would be.
#guard prints ["print([x] + inc(x))"] ["11"]
#guard prints ["print([x] == inc(x) + 11)"] ["True"]
#guard prints ["print(two([x], inc(x)))"] ["1100"]
-- But a literal that initializes a value builds one among its elements
-- in its turn (#1397).
#guard prints ["var ys: List[Int] = [[x], inc(x)]", "print(ys)"] ["[1, 0]"]
#guard prints ["print(xs[[x] + inc(x) - 10])"] ["6"]
#guard rejects ["var d = D(1)", "print(two([d.n], eat(d^)))"] (.uninitializedUse (.field (.var "d") "n"))
#guard rejects ["print([xs[0]] + xs.pop())"]
  (.invalidatedReference (.index (.var "xs") (.int 0)))
#guard prints ["var d = D(1)", "print([d.n] + loud(2))"] ["loud 2", "del 1", "3"]
-- Passed `mut` or `ref`, it is a temporary, not the place, so it is read at
-- once, and it is not a place that `mut` may change.
#guard rejects ["bump([x])"] (.immutablePlace (.var "bump"))
#guard prints ["print(pick([x]) + inc(x))"] ["1"]
#guard prints ["print(pick([xs[0]]) + xs.pop())"] ["11"]
-- The temporary is filled when the call is made, after its other arguments.
#guard prints ["print(both([x], inc(x)))"] ["11"]
-- So is a literal of a call that returns a reference.
#guard rejects ["bump([pick(x)])"] (.immutablePlace (.var "bump"))
#guard prints ["print(pick([pick(x)]) + inc(x))"] ["1"]
#guard prints ["print(both([pick(x)], inc(x)))"] ["11"]
#guard rejects ["var d = D(1)", "print(both([d.n], eat(d^)))"]
  (.uninitializedUse (.field (.var "d") "n"))
#guard rejects ["print(both([xs[0]], xs.pop()))"]
  (.invalidatedReference (.index (.var "xs") (.int 0)))

-- The compiler does not compute an index that holds such a literal when it
-- compiles the program, so it fails only at run time.
#guard runLines (inMain ["print(xs[[-1]])"]) == some (.failed .indexOutOfBounds [])
#guard runLines (inMain ["print(arr[[2]])"]) == some (.failed .indexOutOfBounds [])
#guard runLines (inMain ["print(xs[[1] - 2])"]) == some (.failed .indexOutOfBounds [])

-- An element that is not an `Int` does not convert to the `Int` (#1397).
#guard rejects ["var y: Int = [True]"] (.typeMismatch .int .bool)
#guard rejects ["print(x + [True])"] (.typeMismatch .int (.array .bool 1))
-- A literal of several types that initializes an `Int` is read as one of
-- type `Int`, for the check of its elements to reject.
#guard mainBody ["def main():", "    var y: Int = [1, True]"] ==
  some [.decl "y" .int (some (.list .int [.int 1, .bool true]))]
-- Nor does a literal of `Int`s of any length but 1, in every position
-- (D-0005, #154): it is `noMatchingInit`, the pinned nightly's failed SIMD
-- constraint.
#guard rejects ["var y: Int = []"] (.noMatchingInit .int)
#guard rejects ["var y: Int = [1, 2]"] (.noMatchingInit .int)
#guard rejects ["var y: Int = [1, 2, 3]"] (.noMatchingInit .int)
#guard rejects ["var y: Int = [loud(1), loud(2)]"] (.noMatchingInit .int)
#guard rejects ["var y: Int = [[1, 2]]"] (.noMatchingInit .int)
#guard rejects ["x = [5, 6]"] (.noMatchingInit .int)
#guard rejects ["x = []"] (.noMatchingInit .int)
#guard rejects ["xs[0] = [5, 6]"] (.noMatchingInit .int)
#guard rejects ["var s = S([4, 5], True)"] (.noMatchingInit (.struct "S"))
#guard rejects ["var s = S([], True)"] (.noMatchingInit (.struct "S"))
#guard rejects ["var ys: List[Int] = [[1, 2], [3]]"] (.noMatchingInit (.list .int))
#guard rejects ["var ys: List[Int] = [[], [3]]"] (.noMatchingInit (.list .int))
#guard rejects ["var ys: Array[Int, 2] = [[1, 2], 3]"] (.noMatchingInit (.array .int 2))
#guard runLines (lib ++ ["def ret() -> Int:", "    return [3, 4]", "def main():",
  "    print(ret())"]) == some (.rejected ⟨"ret", .noMatchingInit .int⟩)
#guard runLines (lib ++ ["def ret() -> Int:", "    return []", "def main():",
  "    print(ret())"]) == some (.rejected ⟨"ret", .noMatchingInit .int⟩)
-- Converted by a function, a method or an operator, or as an index, too.
#guard rejects ["print(rd([7, 8]))"] (.noMatchingInit .int)
#guard rejects ["print(own([7, 8]))"] (.noMatchingInit .int)
#guard rejects ["print(rf([]))"] (.noMatchingInit .int)
#guard rejects ["xs.append([2, 3])"] (.noMatchingInit .int)
#guard rejects ["xs.append([])"] (.noMatchingInit .int)
#guard rejects ["var q = Q(1)", "print(q.get([2, 3]))"] (.noMatchingInit .int)
#guard rejects ["print(x + [2, 3])"] (.noMatchingInit .int)
#guard rejects ["print(x + [])"] (.noMatchingInit .int)
#guard rejects ["print([2, 3] < x)"] (.noMatchingInit .int)
#guard rejects ["print([] == x)"] (.noMatchingInit .int)
#guard rejects ["x += [2, 3]"] (.noMatchingInit .int)
#guard rejects ["print(xs[[0, 1]])"] (.noMatchingInit .int)
#guard rejects ["print(xs.pop([]))"] (.noMatchingInit .int)
-- Its elements are `Int`s once each literal in it is: nested, of any length.
#guard rejects ["print(rd([[1], [2]]))"] (.noMatchingInit .int)
#guard rejects ["print(rd([x, x]))"] (.noMatchingInit .int)
#guard rejects ["print(rd([[1, 2], 3]))"] (.noMatchingInit .int)
#guard rejects ["print(rd([[], 3]))"] (.noMatchingInit .int)
#guard rejects ["print(rd([[1, 2]]))"] (.noMatchingInit .int)
-- It is rejected once its elements are read, as the instantiation fails.
#guard rejects ["var z: Int", "var y: Int = [z, 2]"] (.uninitializedUse (.var "z"))
#guard rejects ["var z: Int", "x = [[1, z], 2]"] (.uninitializedUse (.var "z"))
#guard rejects ["var z: Int", "print(rd([z, 2]))"] (.uninitializedUse (.var "z"))
#guard rejects ["var z: Int", "var s = S([z, 2], True)"] (.uninitializedUse (.var "z"))
-- A literal whose elements are not all `Int`s (#153) is rejected before any
-- element is read: where it initializes the `Int`, the first element that
-- does not convert is a type mismatch (#1397); passed to an initializer,
-- it is `noMatchingInit`.
#guard rejects ["var y: Int = [1, True]"] (.typeMismatch .int .bool)
#guard rejects ["var y: Int = [True, 1]"] (.typeMismatch .int .bool)
#guard rejects ["var y: Int = [[1, True]]"] (.typeMismatch .int .bool)
#guard rejects ["x = [[1], True]"] (.typeMismatch .int .bool)
#guard rejects ["xs[0] = [1, True]"] (.typeMismatch .int .bool)
#guard rejects ["var s = S([1, True], True)"] (.noMatchingInit (.struct "S"))
#guard rejects ["var s = S([[1], True], True)"] (.noMatchingInit (.struct "S"))
#guard rejects ["var s = S([[1, True], 3], True)"] (.noMatchingInit (.struct "S"))
#guard rejects ["var q = Q([x, True])"] (.noMatchingInit (.struct "Q"))
#guard rejects ["var ys: List[Int] = [[1, True], [3]]"] (.typeMismatch .int .bool)
#guard rejects ["var ys: Array[Int, 2] = [[1, True], 3]"] (.typeMismatch .int .bool)
#guard rejects ["var ys: List[List[Int]] = [[[1, True]]]"] (.typeMismatch .int .bool)
#guard runLines (lib ++ ["def ret() -> Int:", "    return [1, True]", "def main():",
  "    print(ret())"]) == some (.rejected ⟨"ret", .typeMismatch .int .bool⟩)
#guard rejects ["var z: Int", "var y: Int = [z, True]"] (.typeMismatch .int .bool)
#guard rejects ["var z: Int", "var s = S([z, True], True)"] (.noMatchingInit (.struct "S"))
-- Nor is any other element read first, nor an index computed.
#guard rejects ["var z: Int", "var y: Int = [z + 1, True]"] (.typeMismatch .int .bool)
#guard rejects ["var i: Int", "var y: Int = [xs[i], True]"] (.typeMismatch .int .bool)
#guard rejects ["var y: Int = [arr[5], True]"] (.typeMismatch .int .bool)
#guard rejects ["var b: Bool", "var y: Int = [[b], 1]"] (.typeMismatch .int .bool)
#guard rejects ["ref r = xs[0]", "xs.append(3)", "var y: Int = [r + 1, True]"]
  (.typeMismatch .int .bool)
#guard rejects ["var z: Int", "var y: Int = [z + 1, 2]"] (.uninitializedUse (.var "z"))
-- An element whose check gives such a later error has the type of its
-- operator or call, and a nested literal's failed constraint comes later too.
#guard rejects ["var y: Int = [arr[5] == 1, 2]"] (.typeMismatch .int .bool)
#guard rejects ["print(rd([xs[1 - 2] == 1, 2]))"] (.typeMismatch .int .bool)
#guard rejects ["var d = D(1)", "var y: Int = [eat(d^), d.n > 0]"] (.typeMismatch .int .bool)
#guard rejects ["var y: Int = [[1, 2] == x, 3]"] (.typeMismatch .int .bool)
#guard rejects ["print(rd([rd([1, 2]), True]))"] (.typeMismatch .int .bool)
#guard rejects ["var z: Int", "var y: Int = [rd([z, 2]), 3]"] (.uninitializedUse (.var "z"))
#guard rejects ["var bs: List[Bool] = [True]", "xs.append([bs[-1].copy(), 2])"]
  (.typeMismatch .int .bool)
#guard rejects ["print(rd([xs[[1, 2]], True]))"] (.typeMismatch .int .bool)
-- Where a function, a method or an operator converts it, it is a type
-- mismatch, of its first element that is not an `Int`.
#guard rejects ["print(rd([1, True]))"] (.typeMismatch .int .bool)
#guard rejects ["print(rd([True, False]))"] (.typeMismatch .int .bool)
#guard rejects ["print(rd([[1, True]]))"] (.typeMismatch .int .bool)
#guard rejects ["xs.append([1, True])"] (.typeMismatch .int .bool)
#guard rejects ["var q = Q(1)", "print(q.get([True, 1]))"] (.typeMismatch .int .bool)
#guard rejects ["print(x + [[1, True], 3])"] (.typeMismatch .int .bool)
#guard rejects ["print([1, True] < x)"] (.typeMismatch .int .bool)
#guard rejects ["print(rd([[True], 3]))"] (.typeMismatch .int (.array .bool 1))
#guard rejects ["print(rd([xs, 1]))"] (.typeMismatch .int (.list .int))
#guard rejects ["var z: Int", "print(rd([z, True]))"] (.typeMismatch .int .bool)
#guard rejects ["var z: Int", "print(rd([z + 1, True]))"] (.typeMismatch .int .bool)
#guard rejects ["var z: Int", "print(x + [z * 2, True])"] (.typeMismatch .int .bool)
-- A literal whose element is not an `Int` stays an array where an `Int` is
-- expected of it, as the left operand of a comparison with an `Int`.
#guard rejects ["print([True] < x)"] (.typeMismatch (.array .bool 1) .int)
-- A literal with no type expected is still an array: as an operand of an
-- operator whose other operand is not an `Int`, negated, as the argument of
-- `List[Int](…)`, or bound to a variable. An array has no arithmetic and
-- no negation (#176).
#guard rejects ["print([2] + True)"] (.missingMethod (.array .int 1) "__add__")
#guard rejects ["print(-[1])"] (.missingMethod (.array .int 1) "__neg__")
#guard rejects ["var ys = List[Int]([[1]])"] (.noMatchingInit (.list .int))
#guard rejects ["var a = [1]", "var y: Int = a.copy()"] (.typeMismatch .int (.array .int 1))
-- Every comparison converts a literal to the other operand's `Bool`.
-- Integer literals and values of type `Bool` can reach the initializer,
-- unlike an `Int` variable or an empty literal (#165).
#guard rejects ["var b = True", "print([2] == b)"] (.noMatchingInit .bool)
#guard rejects ["var b = True", "print([True] != b)"] (.noMatchingInit .bool)
#guard rejects ["var b = True", "print([b, b] < b)"] (.noMatchingInit .bool)
#guard rejects ["print(False <= [True])"] (.noMatchingInit .bool)
#guard rejects ["print(True > [1 + 1])"] (.noMatchingInit .bool)
#guard rejects ["print(True >= [[1]])"] (.noMatchingInit .bool)
#guard rejects ["print([1, []] == False)"] (.noMatchingInit .bool)
#guard rejects ["print([True, []] == False)"] (.invalidType .unknown)
#guard rejects ["print([x] == False)"] (.typeMismatch (.array .int 1) .bool)
#guard rejects ["print(True == [x])"] (.typeMismatch .bool (.array .int 1))
#guard rejects ["print(True == [])"] (.typeMismatch .bool .unknown)
#guard rejects ["print([2] == nope)"] (.unknownVariable "nope")
-- A sequence comparison converts each element. The initializer fails
-- before a place is copied or an index is checked at instantiation.
#guard rejects ["var a = [True]", "print(a == [[True]])"] (.noMatchingInit .bool)
#guard rejects ["var a = [True]", "print([[1]] <= a)"] (.noMatchingInit .bool)
#guard rejects ["var bs: List[Bool] = [True]", "print([[True]] == bs)"] (.noMatchingInit .bool)
#guard rejects ["var bs: List[Bool] = [True]", "print(bs[-1] >= [[3]])"] (.noMatchingInit .bool)
#guard rejects ["var ab = [True]", "print(ab[-1] == [[1]])"] (.noMatchingInit .bool)
#guard rejects ["var a = [[True]]", "print([[[1]]] == a)"] (.noMatchingInit .bool)
#guard rejects ["var a = [True]", "print([[a]] == a)"] (.implicitCopy (.array .bool 1))
#guard prints ["var a = [[True]]", "print([[True]] == a)"] ["True"]

-- A value is not a place, so it cannot be passed `mut`: the compiler
-- reports it as a value that may not change (#81).
#guard rejects ["bump([1])"] (.immutablePlace (.var "bump"))

end MojoGrimoireTest.Parse.IntLiteral
