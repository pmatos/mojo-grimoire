import MojoGrimoireTest.Parse.RangeProgram

/-! List traversal, reference lifetimes and loop exits (#1214). -/

namespace MojoGrimoireTest.Parse.ListIteration

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

open RangeProgram

private def withList (body : List String) : List String :=
  "var xs: List[Int] = [1, 2, 3]" :: body

private def test (body : List String) := result (withList body)

#guard test ["for x in xs: print(x)", "for x in xs.__reversed__(): print(x)"] ==
  some (.finished ["1", "2", "3", "3", "2", "1"])
#guard test ["var it = xs.__iter__()", "for x in it:", "    print(x)", "    break",
    "for x in it:", "    if x == 2: continue", "    print(x)"] ==
  some (.finished ["1", "1", "3"])
#guard test ["xs.clear()", "for x in xs: print(x)", "for x in xs.__reversed__(): print(x)"] ==
  some (.finished [])
#guard test ["for x in xs:", "    xs[0] = 9", "    print(x)"] ==
  some (.finished ["9", "2", "3"])
#guard test ["for x in xs^: print(x)"] == some (.finished ["1", "2", "3"])
#guard test ["xs.__iter__"] == some (.rejected ⟨"main", .unsupportedBoundMethod "__iter__"⟩)
#guard test ["print(xs.__reversed__)"] == some (.rejected ⟨"main", .typeMismatch .unknown .unknown⟩)

-- A cursor advances even on a discard. The element need not be implicitly copyable.
#guard result ["var a: List[List[Int]] = [[1], [2]]", "for _ in a: print(5)"] ==
  some (.finished ["5", "5"])
#guard test ["for n in xs:", "    for m in xs.__reversed__():", "        print(n, m)",
    "        break"] == some (.finished ["1 3", "2 3", "3 3"])
#guard test ["print(List[Int](xs.__reversed__()))"] == some (.finished ["[3, 2, 1]"])
#guard test ["var it = xs.__iter__()", "var j = it^", "for n in j: print(n)"] ==
  some (.finished ["1", "2", "3"])
#guard test ["xs.reserve(9)", "var it = xs.__iter__()", "var j = it.copy()", "xs.append(4)",
    "it = xs.__iter__()", "for v in j: print(v)", "for v in it: print(v)"] ==
  some (.finished ["1", "2", "3", "1", "2", "3", "4"])
#guard result (withList ["for x in give(xs): print(x)"])
    ["def give(ref xs: List[Int]) -> ref[xs] List[Int]:", "    print(7)", "    return xs"] ==
  some (.finished ["7", "1", "2", "3"])
#guard rejects (withList ["var it = xs.__iter__()", "var other = List[Int]()",
    "it = other.__iter__()"]) "typeMismatch"
#guard rejects (withList ["var it = xs.__iter__()", "it = xs.__reversed__()"]) "typeMismatch"
#guard rejects (withList ["var it = xs.__iter__()", "var j = it^",
    "for x in it: print(x)"]) "uninitializedUse"
#guard rejects (withList ["var it = xs.__reversed__()", "var ys = xs^",
    "for x in it: print(x)"]) "uninitializedUse"
#guard rejects (withList ["for x in xs:", "    ref y = x", "    y = 2"]) "immutablePlace"
#guard rejects (withList ["xs.__iter__(1)"]) "noMatchingMethod"
#guard rejects (withList ["xs.__reversed__(1)"]) "arityMismatch"
#guard rejects (withList ["xs.__iter__ = 1"]) "immutablePlace"
#guard rejects (withList ["xs.__reversed__"]) "unsupportedBoundMethod"
#guard rejects (withList ["xs.__iter___()"]) "unknownAttribute"
#guard rejects ["var n = 1", "n.__reversed__()"] "unknownAttribute"
#guard outside (withList ["xs.unsafe_take_allocation(1)"]) 2

private def item (traits : String) : List String :=
  ["@fieldwise_init", "struct P(" ++ traits ++ "):", "    var x: Int",
    "    def __deinit__(deinit self): print(9, self.x)"]

private def items (body : List String) := "var xs: List[P] = [P(1), P(2)]" :: body

#guard rejects (items ["for v in xs: print(v.x)"]) "violatedConstraint" (item "Movable")
#guard rejects (items ["xs.__reversed__()"]) "violatedConstraint" (item "Movable")
#guard result (items ["for v in xs^: print(v.x)"]) (item "Movable") ==
  some (.finished ["1", "9 1", "2", "9 2"])
#guard result (items ["var it = xs^.__iter__()", "print(8)", "for v in it^:",
    "    print(v.x)", "    break", "print(7)"]) (item "Copyable, Movable") ==
  some (.finished ["8", "9 2", "1", "9 1", "7"])
#guard result (items ["var it = xs.__iter__()", "_ = it.copy()", "for v in it: print(v.x)",
    "print(7)"]) (item "Copyable, Movable") == some (.finished ["1", "2", "9 1", "9 2", "7"])
#guard rejects (items ["for v in xs:", "    var y = v^"]) "transferFromElement"
    (item "Copyable, Movable")
#guard rejects (items ["var it = xs^.__iter__()", "for v in it: pass"]) "implicitCopy"
    (item "Copyable, Movable")

-- An iterator array owns the snapshots but borrows their source.
#guard result (items ["var a = [xs.__reversed__()]", "var b = a^", "print(8)",
    "for v in b[0]: print(v.x)", "print(7)"]) (item "Copyable, Movable") ==
  some (.finished ["8", "2", "1", "9 1", "9 2", "7"])
#guard rejects (withList ["var a = [xs.__iter__()]", "var ys = xs^",
    "for v in a[0]: print(v)"]) "uninitializedUse"
#guard rejects (withList ["var a = [xs.__iter__(), xs.__iter__()]"]) "argumentExclusivity"
#guard rejects (withList ["var ys = xs.copy()", "var a = [xs.__iter__(), ys.__iter__()]"])
  "typeMismatch"

#guard rejects (withList ["var a = [xs.__iter__()]", "ref r = a", "var b = a^",
    "for v in r[0]: print(v)"]) "uninitializedUse"
#guard rejects (withList ["var a = [xs.__iter__()]", "var b = [a^]", "var ys = xs^",
    "for v in b[0][0]: print(v)"]) "uninitializedUse"
#guard result (items ["var a = [xs.__iter__()]", "var b = [a.copy()]", "print(8)",
    "for v in b[0][0]: print(v.x)", "print(7)"]) (item "Copyable, Movable") ==
  some (.finished ["8", "1", "2", "9 1", "9 2", "7"])

end MojoGrimoireTest.Parse.ListIteration
