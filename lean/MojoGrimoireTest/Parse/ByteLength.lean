import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a list's `byte_length` (#1218). Each verdict and output is the
pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.ByteLength

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def inMain (body : List String) : List String := "def main():" :: body.map ("    " ++ ·)

private def prints (body : List String) (out : List String) (decls : List String := []) : Bool :=
  runLines (decls ++ inMain body) == some (.finished out)

private def rejects (body : List String) (kind : CheckError → Bool)
    (decls : List String := []) : Bool :=
  match runLines (decls ++ inMain body) with
  | some (.rejected ⟨"main", e⟩) => kind e
  | _ => false

private def ints : String := "var xs: List[Int] = [1, 2, 3]"

private def struct (name : String) (fields : List String) : List String :=
  ["@fieldwise_init", s!"struct {name}(Movable):"] ++
    (if fields.isEmpty then ["    pass"] else fields.mapIdx fun i t => s!"    var f{i}: {t}")

-- The length times the stride, whatever the capacity.
#guard prints [ints, "print(xs.byte_length())"] ["24"]
#guard prints ["var xs: List[Bool] = [True, False, True]", "print(xs.byte_length())"] ["3"]
#guard prints ["var xs: List[Int] = []", "print(xs.byte_length())"] ["0"]

-- Structs are padded, nested lists count their headers, and arrays their
-- elements.
#guard prints ["var xs: List[P] = [P(1, True)]", "print(xs.byte_length())"] ["16"]
  (struct "P" ["Int", "Bool"])
#guard prints ["var xs: List[P] = [P(True, 1, True)]", "print(xs.byte_length())"] ["24"]
  (struct "P" ["Bool", "Int", "Bool"])
#guard prints ["var xs: List[E] = [E(), E(), E()]", "print(len(xs), xs.byte_length())"] ["3 0"]
  (struct "E" [])
#guard prints ["var xs: List[Outer] = [Outer(True, Inner(False))]", "print(xs.byte_length())"] ["2"]
  (struct "Outer" ["Bool", "Inner"] ++ struct "Inner" ["Bool"])
#guard prints ["var m: List[List[Int]] = [[1, 2], []]", "print(m.byte_length(), m[0].byte_length(), m[1].byte_length())"]
  ["48 16 0"]
#guard prints ["var m: List[List[Bool]] = [[True]]", "print(m.byte_length())"] ["24"]
#guard prints ["var xs: List[Array[Bool, 3]] = [[True, True, False]]", "print(xs.byte_length())"] ["3"]
#guard prints ["var xs: List[Array[Int, 0]] = [[], []]", "print(len(xs), xs.byte_length())"] ["2 0"]
#guard prints ["var a: Array[List[Int], 2] = [[1], [2, 3]]", "print(a[1].byte_length())"] ["16"]
#guard prints ["var xs: List[P] = [P(True), P(False)]", "print(xs.byte_length())"] ["2"]
  ["@fieldwise_init", "struct P(TrivialRegisterPassable):", "    var a: Bool"]

-- Every way of naming the list.
#guard prints ["var xs: List[Int] = [1]", "f(xs)"] ["8"]
  ["def f(xs: List[Int]):", "    print(xs.byte_length())"]
#guard prints ["var xs: List[Int] = [1]", "f(xs^)"] ["16"]
  ["def f(var xs: List[Int]):", "    xs.append(2)", "    print(xs.byte_length())"]
#guard prints ["print(len(f()))", "var ys = f()", "print(ys.byte_length())"] ["2", "16"]
  ["def f() -> List[Int]:", "    return [1, 2]"]
#guard prints [ints, "var ys = xs.copy()", "var zs = ys^", "print(zs.byte_length())"] ["24"]
#guard prints [ints, "print(xs^.byte_length())"] ["24"]
#guard prints ["var s = S([1, 2])", "print(s.f0.byte_length(), s.size())", "print(s^.f0.byte_length())"]
  ["16 16", "16"]
  (struct "S" ["List[Int]"] ++ ["    def size(self) -> Int:", "        return self.f0.byte_length()"])
#guard prints ["var m: List[List[Int]] = [[1]]", "ref r = m[0]", "print(r.byte_length(), m.byte_length())"]
  ["8 24"]

-- Its result is an `Int` value wherever `len`'s is.
#guard prints [ints, "var n = xs.byte_length()", "n += 1", "print(n, xs.byte_length() - 25)"] ["25 -1"]
#guard prints [ints, "g(xs.byte_length())", "print(xs.byte_length() == 24, 24 < xs.byte_length())"]
  ["Int", "True False"]
  ["def g(x: Int):", "    print(\"Int\")", "def g(x: Bool):", "    print(\"Bool\")"]
#guard prints [ints, "var ys: List[Int] = [xs.byte_length()]", "print(ys[0], ys == [xs.byte_length()])"]
  ["24 True"]
#guard prints [ints, "var ys: List[Int] = []", "print(xs.byte_length() and 3, ys.byte_length() or 5)"]
  ["3 5"]
#guard prints ["var xs: List[Int] = [1]", "print(xs.byte_length() * 9223372036854775807)"] ["-8"]
#guard prints [ints, "xs.byte_length()", "_ = xs.byte_length()", "print(xs[0])"] ["1"]

-- It follows the changes of the length.
#guard prints [ints, "xs.append(4)", "print(xs.byte_length())", "_ = xs.pop()", "_ = xs.pop()",
    "print(xs.byte_length())", "xs.insert(0, 1)", "print(xs.byte_length())", "xs.shrink(1)",
    "print(xs.byte_length())", "xs.resize(5, 0)", "print(xs.byte_length())", "xs.clear()",
    "print(xs.byte_length())"]
  ["32", "16", "24", "8", "40", "0"]

-- It reads the list, which lives until the call: a `mut` argument beside
-- it is accepted, and a reference to an element stays valid.
#guard prints [ints, "f(xs, xs.byte_length())", "print(len(xs))"] ["24", "4"]
  ["def f(mut xs: List[Int], n: Int):", "    xs.append(n)", "    print(n)"]
#guard prints [ints, "ref r = xs[0]", "print(xs.byte_length(), r)"] ["24 1"]
#guard prints ["var xs: List[D] = [D(1), D(2)]", "print(\"len\", xs.byte_length())", "print(\"after\")"]
  ["del 1", "del 2", "len 16", "after"]
  ["@fieldwise_init", "struct D(Movable):", "    var id: Int", "    def __deinit__(deinit self):",
   "        print(\"del\", self.id)"]

-- Misfits, and names and receivers that have no such method.
#guard rejects [ints, "print(xs.byte_length(1))"] (· matches .arityMismatch ..)
#guard rejects [ints, "print(xs.byte_length(True, 2))"] (· matches .arityMismatch ..)
#guard rejects ["var xs: List[Int]", "print(xs.byte_length())"] (· matches .uninitializedUse ..)
#guard rejects [ints, "var ys = xs^", "print(xs.byte_length())"] (· matches .uninitializedUse ..)
#guard rejects [ints, "print(xs.byte_count())"] (· matches .unknownAttribute ..)
#guard rejects ["var a: Array[Int, 2] = [1, 2]", "print(a.byte_length())"] (· matches .unknownAttribute ..)
#guard rejects ["var k = 1", "print(k.byte_length())"] (· matches .unknownAttribute ..)
#guard rejects ["var p = P(1)", "print(p.byte_length())"] (· matches .unknownAttribute ..)
  (struct "P" ["Int"])
#guard rejects [ints, "ref r = xs.byte_length()", "print(r)"] (· matches .escapingReference ..)

-- A struct's own method of the name is its own.
#guard prints ["var p = P(1)", "print(p.byte_length())"] ["7"]
  (struct "P" ["Int"] ++ ["    def byte_length(self) -> Int:", "        return 7"])

end MojoGrimoireTest.Parse.ByteLength
