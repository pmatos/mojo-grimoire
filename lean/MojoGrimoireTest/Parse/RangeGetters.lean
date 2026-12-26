import MojoGrimoireTest.Parse.RangeProgram

/-!
Range subscripts and explicit getter calls (#239). A getter computes
an integer, even when the index is outside the range. An ordinary
subscript of the resulting integer still selects its single lane.
-/

namespace MojoGrimoireTest.Parse.RangeGetters

open MojoGrimoireTest.Parse.RangeProgram

-- Each negative index agrees at every setting of the pin. At or
-- above the length the model follows the ordinary builds, as ruled
-- on 2026-12-16. ASSERT=all alone can stop at the upper bound.
#guard prints ["var r = range(3)", "print(r[-1], r[10])"] ["-1 10"]
#guard prints ["var r = range(3)", "var k = 3", "print(r[k], r[3])"] ["3 3"]
#guard prints ["var r = range(1, 4)", "var k = -1", "print(r[k], r[3])"] ["0 4"]
#guard prints ["var r = range(4, 11, 3)", "var k = 10", "print(r[-1], r[3], r.__getitem__(k))"]
  ["1 13 34"]
#guard prints ["var a = range(0)", "var b = range(2, 2)", "var c = range(4, 11, 3)",
  "c.idx = -1", "print(a[0], b[0], c[0])"] ["0 2 4"]
#guard prints ["var r = range(11, -2, -3)", "r.idx = 1", "print(r[2])"] ["5"]
#guard prints ["var r = range(3, 10, 2)", "r.idx = -1", "var s = r.__iter__()",
  "print(s.idx, s[2], List[Int](s))"] ["-1 7 []"]
#guard prints ["var r = range(9223372036854775807, -10, -2)", "print(r[-1])"] ["-9223372036854775807"]
#guard prints ["var r = range(4)", "var i = -1", "print(r[i], r[i][0], r[i].copy())"] ["-1 -1 -1"]

-- The index expression can advance the receiver before the getter
-- reads it. In the first form only the index contributes to the result.
#guard prints ["var r = range(8)", "print(r[next(r)])", "print(r.curr, r[0])"]
  ["0", "1 0"] (raises := true)
#guard prints ["var r = range(3, 21)", "print(r[next(r)])", "print(r.start, r[0])"]
  ["7", "4 4"] (raises := true)
#guard prints ["var r = range(1, 21, 2)", "print(r[next(r)])", "print(r.start, r[0])"]
  ["5", "3 3"] (raises := true)
#guard prints ["var r = range(7, -21, -2)", "print(r[next(r)])", "print(r.start, r[0])"]
  ["-9", "5 5"] (raises := true)
#guard prints ["var r = range(2, 14, 3)", "var xs = List[Int](r)",
  "print(r[xs.index(next(r))])", "print(r.start)"] ["5", "5"] (raises := true)
#guard prints ["var r = range(2, 14, 3)", "print(r[0], next(r), r[0], r.__next__(), r[0])",
  "print(r.start)"] ["2 2 5 5 8", "8"] (raises := true)
#guard prints ["var r = range(1, 21, 2)",
  "print(r.__getitem__(1), next(r), r.__getitem__(1), r[1], r[1][0])"] ["3 1 5 5 5"] (raises := true)
#guard prints ["var r = range(1, 21, 2)", "var rs = [r, r]",
  "print(rs[1][0], next(rs[1]), rs[1][0])", "print(rs[0][1], rs[1][1])"]
  ["1 1 3", "3 5"] (raises := true)

-- A literal used as an index takes no expected type. Its misfit is
-- the same on an explicit call, a read, a nested place and a write.
#guard rejects ["var r = range(3)", "print(r[[1]])"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(r.__getitem__([1]))"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(r[[]])"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(r.__getitem__([]))"] "typeMismatch"
#guard rejects ["var r = range(3)", "r[[]] = 4"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(r[[]][0])"] "typeMismatch"
#guard rejects ["var r = range(3)", "r[[]].copy()"] "typeMismatch"
#guard rejects ["var r = range(3)", "ref x = r[[]]"] "typeMismatch"
#guard rejects ["var r = range(3)", "r[[]][0] = 2"] "typeMismatch"
#guard rejects ["var r = range(3)", "r.__setitem__([], 4)"] "unknownAttribute"
#guard rejects ["var r = range(3)", "ref x = r[True]"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(r.__getitem__())"] "arityMismatch"
#guard rejects ["var r = range(3)", "print(r[::2])"] "typeMismatch"
#guard rejects ["var r = range(3)", "ref x = r[::2]"] "typeMismatch"
#guard rejects ["var r = range(3)", "r[1:2] = z"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(r[nope:])"] "unknownVariable"
#guard rejects ["var r = range(4)", "ref x = r[::missing]"] "unknownVariable"

-- A local collection name is a range here. Its subscript is typed
-- before a reference binding or a mismatch in an earlier print argument.
private def namedRange := ["var List = range(5)", "var i = 1"]

#guard rejects (namedRange ++ ["ref x = List[missing]"]) "unknownVariable"
#guard rejects (namedRange ++ ["ref x = List[Int]"]) "typeMismatch"
#guard rejects (namedRange ++ ["ref x = List[i]"]) "escapingReference"
#guard rejects (namedRange ++ ["print(print(1), List[missing])"]) "unknownVariable"
#guard rejects (namedRange ++ ["print(print(1), List[Int])"]) "typeMismatch"
#guard rejects (namedRange ++ ["print(print(1), List[i])"]) "notPrintable"
#guard rejects (namedRange ++ ["List[True]()"]) "typeMismatch"
#guard rejects (namedRange ++ ["List[False](missing)"]) "typeMismatch"
#guard rejects (namedRange ++ ["List[None]()"]) "typeMismatch"
#guard rejects (namedRange ++ ["List[Int](missing)"]) "typeMismatch"
#guard rejects ["var List = 5", "List[Int](missing)"] "typeMismatch"
#guard rejects (namedRange ++ ["ref x = List[Int](missing)"]) "typeMismatch"
#guard prints ["ref x = List[Int]()", "print(x)"] ["[]"]
#guard rejects (namedRange ++ ["var x = List[List[i]]()"]) "missingMethod"

-- The inner getter supplies the first index. Only the outer result
-- is called in the second spelling.
private def namedPair := namedRange ++ ["var Array = range(5)"]

#guard rejects (namedPair ++ ["var x = Array[List[i], 1]"]) "arityMismatch"
#guard rejects (namedPair ++ ["var x = Array[List[i], 1]()"]) "arityMismatch"
#guard rejects (namedPair ++ ["var x = Array[List[missing], 1]()"]) "unknownVariable"
#guard rejects (namedPair ++ ["var x = Array[List[Int], 1]()"]) "typeMismatch"
#guard rejects (namedPair ++ ["var x: Array[List[i], 1]"]) "valueAsType"
#guard rejects ["var r = range(5)", "ref List = r", "var Array = 5", "var i = 1",
  "var x: Array[List[i], 1]"] "valueAsType"

-- A loop counter also hides a collection name. An index error comes
-- before binding a reference or converting another argument of print.
#guard rejects ["for List in range(5):", "    ref x = List[missing]"] "unknownVariable"
#guard rejects ["for List in range(5):", "    ref x = List[Int]"] "typeMismatch"
#guard rejects ["for List in range(5):", "    print(print(1), List[Int])"] "typeMismatch"
#guard rejects ["for Array in range(5):", "    ref x = Array[missing, 1]"] "unknownVariable"
#guard rejects ["for Array in range(5):", "    print(print(1), Array[Int, 1])"] "arityMismatch"
#guard rejects ["var i = 0", "for Array in range(5):", "    ref x = Array[i, 1]"] "arityMismatch"
#guard rejects ["var i = 0", "for List in range(5):", "    print(print(1), List[i])"] "notPrintable"
#guard rejects ["var i = 0", "for List in range(5):", "    ref x = List[i]"] "escapingReference"

-- A declared getter can supply the inner index too. Only an actual
-- call of its result requires a callable value.
private def getterStruct := ["@fieldwise_init", "struct S(Movable):", "    var x: Int",
  "    def __getitem__(self, i: Int) -> Int:", "        return self.x + i"]
private def getterPair := ["var List = S(1)", "var i = 1", "var Array = range(5)"]

#guard prints (getterPair ++ ["print(List[i])"]) ["2"] getterStruct
#guard rejects (getterPair ++ ["ref x = List[i]()"]) "missingMethod" getterStruct
#guard rejects (getterPair ++ ["ref x = List[i](missing)"]) "unknownVariable" getterStruct
#guard rejects (getterPair ++ ["var x = Array[List[i], 1]"]) "arityMismatch" getterStruct
#guard rejects (getterPair ++ ["Array[List[i], 1]()"]) "arityMismatch" getterStruct
#guard rejects (getterPair ++ ["var x: Array[List[i], 1]"]) "valueAsType" getterStruct

-- Index errors in the range and its lane are typed before matching
-- the first argument of print. A valid lane leaves the mismatch visible.
#guard rejects ["var r = range(3)", "print(print(1), r[missing][0])"] "unknownVariable"
#guard rejects ["var r = range(3)", "print(print(1), r[True][0])"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(print(1), r[0][missing])"] "unknownVariable"
#guard rejects ["var r = range(3)", "print(print(1), r[0][0])"] "notPrintable"

-- Calling a computed element checks the arguments of the call first.
#guard rejects (namedRange ++ ["var x = List[i](missing)"]) "unknownVariable"
#guard rejects (namedRange ++ ["ref x = List[i](missing)"]) "unknownVariable"
#guard rejects (namedRange ++ ["ref x = List[i]()"]) "missingMethod"
#guard rejects (namedRange ++ ["print(print(1), List[i](1))"]) "missingMethod"
#guard rejects ["var r = range(5)", "var i = 1", "ref x = r[i](missing)"] "unknownVariable"
#guard rejects ["var r = range(5)", "var i = 1", "ref x = r[i]()"] "missingMethod"
#guard rejects ["var List = 5", "ref x = List[missing]()"] "unknownVariable"
#guard rejects ["var List = 5", "var i = 1", "ref x = List[i]()"] "missingMethod"
#guard rejects ["var List = 5", "var Array = range(5)", "var i = 1",
  "var x = Array[List[i], 1]()"] "arityMismatch"
#guard rejects ["var List = range(5)", "var Array = 5", "var i = 1",
  "var x = Array[List[i], 1]()"] "arityMismatch"

-- A literal used as the range index cannot match. A copy of its
-- elements cannot hide the mismatch or an earlier undeclared name.
private def literalIndex := ["var r = range(5)", "var xs: List[Int] = [1]"]

#guard rejects (literalIndex ++ ["print(r.__getitem__([xs]))"]) "typeMismatch"
#guard rejects (literalIndex ++ ["r[[xs]] = 4"]) "typeMismatch"
#guard rejects (literalIndex ++ ["r[[xs]] += 4"]) "typeMismatch"
#guard rejects (literalIndex ++ ["r[[xs]][0]"]) "typeMismatch"
#guard rejects (literalIndex ++ ["r[[xs]][0] = 4"]) "typeMismatch"
#guard rejects (literalIndex ++ ["ref x = r[[xs]][0]"]) "typeMismatch"
#guard rejects (literalIndex ++ ["r[[xs, missing]] = 4"]) "unknownVariable"


-- A malformed call has no result for the loop to inspect. A valid
-- scalar element is no value that a loop can go over (#1597).
#guard rejects ["var r = range(5)", "for i in r.__getitem__(): print(i)"] "arityMismatch"
#guard rejects ["var r = range(5)", "var j = r.__getitem__(1, 2)", "for i in j: print(i)"]
  "arityMismatch"
#guard rejects ["var r = range(5)", "for i in r.__getitem__(1, missing): print(i)"]
  "unknownVariable"
#guard rejects ["var r = range(5)", "for i in iter(r.__getitem__()): print(i)"]
  "arityMismatch"
#guard rejects ["var r = range()", "for i in r[1]: print(i)"] "noMatchingInit"
#guard rejects ["var r = range()", "for i in r.__getitem__(1): print(i)"] "noMatchingInit"
#guard rejects ["var r = range(5)", "for i in r[1]: print(i)"] "missingMethod"
#guard rejects ["var r = range(5)", "for i in r.__getitem__(1): print(i)"] "missingMethod"
#guard rejects ["var r = range(5)", "print(reversed(r.__getitem__()))"] "arityMismatch"
#guard rejects ["var r = range(5)", "var getter = r.__getitem__"] "unsupportedBoundMethod"
#guard roundTrip ["var r = range(3)", "print(r[-1], r[1][0], r.__getitem__(2))"]

-- Passing the result by reference makes an immutable temporary,
-- including when the argument is transferred.
private def same := ["def same(ref x: Int) -> ref[x] Int:", "    return x"]

-- Each index runs once, before the next index or argument and
-- before the range's fields are read.
#guard prints ["var r = range(2, 24, 2)", "ref y = same(r[next(r)][0])", "print(y)",
  "print(r.start)"] ["8", "4"] same true
#guard prints ["var r = range(2, 24, 2)", "ref y = same(r[next(r)].copy())", "print(y)",
  "print(r.start)"] ["8", "4"] same true
#guard prints ["var r = range(2, 24, 2)", "ref y = same(r.__getitem__(next(r)))", "print(y)",
  "print(r.start)"] ["8", "4"] same true

private def tag := ["def tag(x: Int) -> Int:", "    print(x)", "    return x"]

#guard prints ["var rs = [range(tag(3), tag(11), tag(2))]",
  "print(tag(7), rs[tag(0)][tag(1)][tag(0)], tag(8))"]
  ["3", "11", "2", "7", "0", "1", "0", "8", "7 5 8"] tag
#guard prints ["var rs = [range(tag(3), tag(11), tag(2))]",
  "print(tag(7), rs[tag(0)][tag(1)].copy(), tag(8))"]
  ["3", "11", "2", "7", "0", "1", "8", "7 5 8"] tag

#guard prints ["var r = range(5)", "ref x = same(r[1]^)", "print(x)"] ["1"] same
#guard rejects ["var r = range(5)", "ref x = same(r[1]^)", "x = 5"] "immutablePlace" same
#guard rejects ["var r = range(5)", "ref x = same(r[1][0]^)", "x = 5"] "immutablePlace" same
#guard rejects ["var r = range(5)", "ref x = same(r[1])", "x = 5"] "immutablePlace" same
#guard rejects ["var r = range(5)", "ref x = r[1]^"] "escapingReference"

-- A scalar lane supplies a temporary for write-back (#222).
-- Its type must fit the parameter before the write-back is checked.
#guard rejects ["var r = range(5)", "print(next(r[0][0]))"] "typeMismatch" [] true
#guard rejects ["var r = range(5)", "print(next(r[0]))"] "immutablePlace" [] true
#guard rejects ["var r = range(5)", "print(next(r.__getitem__(0)))"] "immutablePlace" [] true
#guard rejects ["var r = range(5)", "print(next(r[missing]))"] "unknownVariable" [] true
#guard rejects ["var r = range(5)", "print(next(r.__getitem__()))"] "arityMismatch" [] true
#guard rejects ["var n: Int = 3", "read_value(n)"] "typeMismatch"
  ["def read_value(v: Int) raises:", "    print(next(v[0]))"] true
#guard rejects ["var n: Int = 3", "read_value(n)"] "immutablePlace"
  ["def read_value(v: Int) raises:", "    print(next(v))"] true

-- A range getter is immutable before the assigned expression is
-- considered. A lane setter on its result first types its argument.
private def zero := ["def zero() -> Int:", "    return 0"]

#guard rejects ["var r = range(3)", "r[1] += 1"] "immutablePlace"
#guard rejects ["var r = range(3)", "r[1][True] = 4"] "typeMismatch"
#guard rejects ["var r = range(3)", "bump(r[1][0])"] "immutablePlace"
  ["def bump(mut x: Int) -> Int:", "    x += 2", "    return x + 3"]
#guard rejects ["var r = range(3)", "r.__getitem__ = 2"] "immutablePlace"
#guard rejects ["var r = range(3)", "r[0] = missing"] "immutablePlace"
#guard rejects ["var r = range(3)", "r[zero()][0] += 1"] "immutablePlace" zero
#guard rejects ["var r = range(3)", "r[0][zero()] += True"] "typeMismatch" zero
#guard rejects ["var r = range(3)", "r[0][0] = True"] "typeMismatch"
#guard rejects ["var r = range(3)", "r[0][0] = [True]"] "typeMismatch"
#guard rejects ["var r = range(3)", "r[0][0] = [1, True]"] "typeMismatch"
#guard rejects ["var r = range(3)", "r[0][0] = missing"] "unknownVariable"
#guard rejects ["var r = range(3)", "r[0][0] += missing"] "unknownVariable"
#guard rejects ["var r = range(3)", "var n: Int", "r[0][0] = n"] "immutablePlace"

-- A borrowed or consuming list traversal can supply the index. A
-- stored iterator starts a fresh traversal after an early break.
private def indices := ["var r = range(-1, 5)", "var xs: List[Int] = [2, 0, 3]"]

#guard prints (indices ++ ["for q in xs:", "    print(q, r[q])"]) ["2 1", "0 -1", "3 2"]
#guard prints (indices ++ ["for q in xs^:", "    print(q, r[q])"]) ["2 1", "0 -1", "3 2"]
#guard prints (indices ++ ["for q in xs.__reversed__():", "    print(q, r[q])"]) ["3 2", "0 -1", "2 1"]
#guard prints (indices ++ ["var it = xs.__iter__()", "for q in it:", "    print(r[q])", "    break",
  "for q in it:", "    print(r[q])"]) ["1", "1", "-1", "2"]

-- A result passed by reference needs its temporary. Each call at the root
-- of a further subscript runs when that operand is reached (#83).
private def traced := ["def same(ref x: Int) -> ref[x] Int:", "    print(90, x)",
  "    return x", "def tag(x: Int) -> Int:", "    print(60, x)", "    return x"]

#guard prints ["var r = range(2, 24, 2)", "print(tag(7), same(r[next(r)])[tag(0)], tag(8))",
  "print(next(r))"] ["60 7", "90 8", "60 0", "60 8", "7 8 8", "4"] traced true
#guard prints ["var r = range(2, 24, 2)",
  "print(same(r[next(r)][0])[tag(0)], same(r[next(r)].copy())[tag(0)])", "print(next(r))"]
  ["90 8", "60 0", "90 14", "60 0", "8 14", "6"] traced true
#guard prints ["var r = range(2, 24, 2)", "var n = 0",
  "while n < 2 and same(r[next(r)])[tag(0)] < 23:", "    print(n)", "    n += 1",
  "print(next(r))"] ["90 8", "60 0", "0", "90 14", "60 0", "1", "6"] traced true

-- A discarded value still evaluates both indices, without retaining a
-- fresh cell for each number. Compare to the same run with no discards.
private def discards := ["", "_ = ", "_: Int = ", "var _: Int = "]

#guard discards.all fun form => prints ["var r = range(2, 48, 2)", "for i in range(3):",
  "    " ++ form ++ "r[tag(next(r))][tag(0)]", "print(next(r))"]
  ["60 2", "60 0", "60 4", "60 0", "60 6", "60 0", "8"] traced true

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp in
private def retainedCells (body : List String) : Option Nat := do
  let source ← (parseSubset (program ("var r = range(3)" :: body))).toOption
  let ir ← (checkedElaboration source).toOption
  let main ← findFun ir "main"
  let m : Machine := ⟨#[], #[], maxDepth, Thunk.mk fun _ => trivialStructs ir.structs, none, [], none, .ofStructs ir.structs, {}⟩
  let (.ok _, after) := (callFun ir 10000 main []).run m | none
  return after.store.size

#guard (retainedCells []).any fun n =>
  discards.all fun form => retainedCells [form ++ "r[0][0]"] == some n

#guard (retainedCells []).any fun n => retainedCells ["_ = len(r[0][0])"] == some n

end MojoGrimoireTest.Parse.RangeGetters
