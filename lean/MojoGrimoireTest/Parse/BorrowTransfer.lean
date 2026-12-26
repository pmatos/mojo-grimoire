import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
A bare transfer in a borrowing position (#84). Read and reference calls
already borrow their argument. Built-in `print` and `len` do too, and the
left test of a mixed `and` or `or` copies even a transferred receiver into
an owning `self`. Parse each program from text to exercise inference.
-/

namespace MojoGrimoireTest.Parse.BorrowTransfer

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def go (decls body : List String) : Option Outcome :=
  let lines := decls ++ ["def main():"] ++ body.map ("    " ++ ·)
  (parse ("\n".intercalate lines)).toOption.map (run · 100000)

-- A noncopyable struct passed by read or reference stays usable. A
-- transfer cannot be changed through, and an owning parameter moves it.
private def arg (conv : String) : Option Outcome :=
  go ["@fieldwise_init", "struct S(Movable):", "    var k: Int",
      s!"def rd({conv}s: S) -> Int:", "    return s.k"]
    ["var s = S(7)", "print(rd(s^))", "print(s.k)"]

#guard arg "" == some (.finished ["7", "7"])
#guard arg "ref " == some (.finished ["7", "7"])
#guard arg "mut " matches some (.rejected ⟨"main", .immutablePlace _⟩)
#guard arg "var " matches some (.rejected ⟨"main", .uninitializedUse _⟩)

-- The built-ins borrow only direct transfers, including when a call's
-- value is used. A printed place is still read after the other arguments.
#guard go [] ["var a = [1, 2]", "var b: List[Int] = [3, 4]",
    "print(a^, b^, len(a^), len(b^))", "var u = print(a^, b^, b.pop())",
    "print(a[0], b[0])"] ==
  some (.finished ["[1, 2] [3, 4] 2 2", "[1, 2] [3] 4", "1 3"])
#guard go ["def f(a: List[Int]):", "    print(a^)"]
    ["var a: List[Int] = [1]", "f(a)"] matches
  some (.rejected ⟨"f", .transferFromBorrowed _⟩)
#guard go [] ["var a = [[1]]", "print(len(a[0]^))"] matches
  some (.rejected ⟨"main", .transferFromElement _⟩)
#guard go ["def take(var a: List[Int]) -> Int:", "    return a[0]"]
    ["var a: List[Int] = [1]", "print(a^, take(a^))"] matches
  some (.rejected ⟨"main", .uninitializedUse _⟩)

-- An ordinary declaration hiding either built-in keeps its own convention.
private def hidden (f : String) : Option Outcome :=
  go [s!"def {f}(var a: List[Int]) -> Int:", "    return a[0]"]
    ["var a: List[Int] = [1]", s!"var y = {f}(a^)", "var z = a[0]"]

#guard hidden "print" matches some (.rejected ⟨"main", .uninitializedUse _⟩)
#guard hidden "len" matches some (.rejected ⟨"main", .uninitializedUse _⟩)

private def test (conv : String) (line : String) : Option Outcome :=
  go ["@fieldwise_init", "struct S(ImplicitlyCopyable):", "    var n: Int",
      s!"    def __bool__({conv}self) -> Bool:", "        print(\"bool\", self.n)",
      "        return self.n > 0", "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]
    ["var a = S(3)", line, "print(a.n)"]

#guard test "var " "print(a^ or False)" ==
  some (.finished ["bool 3", "del 3", "True", "3", "del 3"])
#guard test "deinit " "print(a^ and True)" ==
  some (.finished ["bool 3", "True", "3", "del 3"])
#guard test "mut " "print(a^ and True)" matches some (.rejected ⟨"main", .immutablePlace _⟩)
#guard test "" "print(False or a^, not a^)" ==
  some (.finished ["bool 3", "bool 3", "True False", "3", "del 3"])
#guard test "var " "print(False or a^)" matches some (.rejected ⟨"main", .uninitializedUse _⟩)
#guard test "var " "print(not a^)" matches some (.rejected ⟨"main", .uninitializedUse _⟩)
#guard test "" "var r = a^ or S(4)" matches some (.rejected ⟨"main", .uninitializedUse _⟩)

-- A borrowed transfer in a call that a place names, or on a reference, is a use like any other:
-- the variable dies after it (`bt_p2`, `bt_p7`).
private def dying (body : List String) : Option Outcome :=
  go ["@fieldwise_init", "struct S(Copyable):", "    var n: Int",
      "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
      "    def rd(self, s: S):", "        print(\"rd\", s.n)",
      "def next(s: S) -> S:", "    return S(s.n + 1)"] body

#guard dying ["var r = S(1)", "print(next(r^).n)", "print(\"end\")"] ==
  some (.finished ["del 1", "2", "del 2", "end"])
#guard dying ["var xs = [S(1)]", "for ref w in xs:", "    var q = S(5)", "    w.rd(q^)", "    print(\"i\")"] ==
  some (.finished ["rd 5", "del 5", "i", "del 1"])

end MojoGrimoireTest.Parse.BorrowTransfer
