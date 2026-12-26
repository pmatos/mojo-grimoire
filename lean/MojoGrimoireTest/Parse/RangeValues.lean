import MojoGrimoire.Check.Elaboration
import MojoGrimoireTest.Parse.RangeProgram

/-!
Range values (#239). Exercise the source path, including the nominal
types of the three results, expression order, rejected uses and the
remaining forms outside the subset.
-/

namespace MojoGrimoireTest.Parse.RangeValues

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
  MojoGrimoire.Print

open MojoGrimoireTest.Parse.RangeProgram

-- The raw syntax does not contain any inferred type or loop variable.
#guard roundTrip ["var r = range(5)", "ref alias = r", "for i in alias: print(r[i])"]
#guard roundTrip ["var r = range(1, 7, 2)", "var a = r.copy()", "var s = a.__iter__()",
  "r.idx = 1", "print(List[Int](s), r.__getitem__(1))"]
#guard roundTrip ["var r = range(1, 3)", "print(r[1:2])"]
#guard typeName (RangeType.mk .zero .int).ty == "_ZeroStartingRange"
#guard (rangeType? (.struct "_ZeroStartingRange")).isNone
#guard prints ["var r = range(5)", "var s = _ZeroStartingRange(7)", "print(r.end, s.end)"]
  ["5 7"] ["@fieldwise_init", "struct _ZeroStartingRange(Copyable):", "    var end: Int"]
#guard prints ["var r = range(3)", "var s = _ZeroStartingRange(7)", "print(r.end, s.end)",
  "print(42)"] ["3 7", "drop 7", "42"]
  ["@fieldwise_init", "struct _ZeroStartingRange(Movable):", "    var end: Int",
   "    def __deinit__(deinit self):", "        print(\"drop\", self.end)"]
#guard rejects ["var i: Int", "var r = range(i)", "print(r.end)"] "uninitializedUse"
#guard prints ["var r = range(1, 7, 2)", "var s = r^", "s.start = 2", "print(r.start, s.start)"]
  ["1 2"]
#guard prints ["var n = 2", "_ = range(0, n)", "range(n)", "var r = range(n)",
  "_ = r^", "print(r.end)"] ["2"]

-- Constructor arguments are read once every argument has been evaluated.
private def bump := ["def bump(mut x: Int) -> Int:", "    x += 2", "    return x + 3"]

#guard prints ["var n = 1", "var r = range(n, bump(n))", "print(r.start, r.end, n)"]
  ["3 6 3"] bump
#guard prints ["var r = range(2, 8, 2)", "var s = r.__init__(r.start, bump(r.start), 1)",
  "print(List[Int](s), r.start)"] ["[4, 5, 6] 4"] bump
#guard prints ["var r = range(1, 7, 2)", "ref x = r^", "x.start = 2", "print(r.start, x.start)"]
  ["2 2"]
#guard prints ["var r = range(3)", "for i in r.__iter__(): print(i)", "print(r.curr)"]
  ["0", "1", "2", "0"]
#guard prints ["var r = range(3, 10, 2)", "r.idx = -1", "var s = r.__iter__()",
  "print(s.idx, List[Int](s))"] ["-1 []"]
#guard prints ["var r = range(5, 0, -1)", "r.step = 0", "for i in r:", "    print(i)",
  "    break"] ["5"]
#guard result ["var r = range(5, 0, -1)", "r.step = 0", "print(List[Int](r))"] ==
  some (.failed .outOfFuel [])
#guard prints ["var r = range(5, 0, -1)", "r.step = 0", "r.idx = 1", "print(List[Int](r))"] ["[]"]
#guard prints ["var r = range(0, 5, 1)", "r.step = 0", "print(List[Int](r))"] ["[]"]
#guard prints ["var r = range(2, 9, 2)", "var s = r.__init__(5, 6, 0, 5)",
  "print(s.start, s.end, s.step, s.idx)"] ["0 0 1 5"]

#guard rejects ["var r = range(3)", "ref x = r.__iter__()"] "escapingReference"
#guard rejects ["var r = range(3)", "r.copy = 6"] "immutablePlace"
#guard rejects ["var r = range(3)", "r = range(0, 3)"] "typeMismatch"
#guard rejects ["var r = range(3)", "print(r.start)"] "unknownAttribute"
#guard rejects ["var r = range(3)", "print(r.__init__(True))"] "noMatchingMethod"
#guard rejects ["var r = range(3)", "var b = False", "b.__init__(r)"] "noMatchingMethod"
#guard rejects ["var n = 0", "n.__init__([range(3), 0])"] "noMatchingMethod"
#guard rejects ["var n = 0", "n.__init__([0, range(3)])"] "noMatchingMethod"
#guard rejects ["var n = 0", "n.__init__([range(3), missing])"] "unknownVariable"
#guard rejects ["var n = 0", "n.__init__([missing, range(3)])"] "unknownVariable"
#guard rejects ["var r = range(3)", "var n = 0", "n.__init__([r, 0])"] "noMatchingMethod"
#guard rejects ["var n = False", "n.__init__([range(3), 0])"] "noMatchingMethod"
#guard rejects ["var n = 0", "n.__init__([[0, range(3)]])"] "noMatchingMethod"
#guard rejects ["var n = 0", "n.__init__([[missing, range(3)]])"] "unknownVariable"
#guard rejects ["var n = 0", "n.__init__([range(unknown), 0])"] "unknownVariable"
#guard rejects ["var n = 0", "n.__init__([range(1), range(True)])"] "noMatchingMethod"

-- Numeric constraints are checked after ordinary typing. The compiler
-- diagnoses the same constraint with two different notes across builds.
#guard rejects ["var r = range(True)"] "violatedConstraint"
#guard rejects ["var r = range(True)", "var x: Int = r.end"] "typeMismatch"
#guard rejects ["var r = range(True)", "var xs = List[Int](r)"] "noMatchingInit"
#guard rejects ["var r = range(True, 1)"] "violatedConstraint"
#guard rejects ["var n = 1", "var r = range(True, n)"] "noMatchingInit"

-- A direct range and a stored range name the same type in a diagnostic.
private def boolMissing : Option Outcome :=
  some (.rejected ⟨"main", .missingMethod (RangeType.mk .zero .bool).ty "__neg__"⟩)

#guard result ["_ = -range(True)"] == boolMissing
#guard result ["_ = -range([True])"] == boolMissing
#guard result ["var r = range(True)", "_ = -r"] == boolMissing
private def flag := ["def flag() -> Bool:", "    return True"]

#guard result ["var f = flag", "_ = -range(f())"] flag == boolMissing
#guard result ["var f = flag", "var r = range(f())", "_ = -r"] flag == boolMissing
#guard rejects ["var r = range(range(range(1)))"] "noMatchingInit"

-- A core program can supply the private type without constructing a
-- first value. The named initializer has the same numeric constraint.
private def namedRange (elem : Ty) (bound : Expr) : Program :=
  let t := (RangeType.mk .zero elem).ty
  let body := [Stmt.decl "r" t none,
    .decl "s" t (some (.method (.var "r") "__init__" [bound])),
    .print [.place (.field (.var "s") "end")]]
  { structs := [], funs := [⟨"main", [], .noneType, body, none, false⟩] }

#guard run (namedRange .int (.int 3)) 1000 == .finished ["3"]
#guard run (namedRange .bool (.bool true)) 1000 ==
  .rejected ⟨"main", .violatedConstraint .bool "range"⟩

-- Existing boundaries. A local declaration of a name takes precedence.
#guard prints ["var r = range(3)", "print(len(r))"] ["3"]
#guard prints ["var r = range(3)", "print(r.__len__())"] ["3"]
#guard rejects ["var r = range(3)", "var f = r.__len__"] "unsupportedBoundMethod"
#guard prints ["var r = range(3)", "var s = reversed(r)", "print(len(s))", "for x in s: print(x)"]
  ["3", "2", "1", "0"]
#guard prints ["var r = range(3)", "var s = r.__reversed__()", "print(len(s))",
  "for x in s: print(x)"] ["3", "2", "1", "0"]
#guard outside ["var r = range(1, 3, 1)", "print(r._signed_count())"] 2
#guard rejects ["var r = range(3)", "print(r.__next__())"] "raisingCall"
#guard prints ["var r = range(3)", "print(r.bounds()[0])"] ["3"]
-- Between floating-point numbers the length counts with the integer parts of the three numbers.
#guard prints ["print(len(range(0.0, 1.0, 0.25)), len(range(0.0, 10.0, 2.5)), len(reversed(range(0.0, 9.0, 1.0))))"] ["0 5 0"]
#guard outside ["var r = range(3)", "print(r.dtype)"] 0
#guard rejects ["var r = range(3)", "var f = r.__iter__"] "unsupportedBoundMethod"
#guard prints ["print(range(3).end)"] ["3"]
#guard prints ["var r = range(3)", "r.curr = 1", "print(List[Int](r))"] ["[1, 2]"]
#guard prints ["var r = range(2, 4)", "ref y = r.start", "y = 3", "print(r.start)"] ["3"]
#guard prints ["var r = range(2, 4)", "bump(r.start)", "print(r.start)"] ["4"] bump
#guard prints ["var r = range(3)", "r.end[0] = 1", "print(r.end)"] ["1"]
#guard rejects ["var r = range(3)", "var len = 5", "print(len(r))"] "missingMethod"
#guard rejects ["var r = range(3)", "var s: range = r"] "ambiguousCall"
#guard rejects ["var r = range(3)", "var t: range = r.__iter__()"] "ambiguousCall"
#guard rejects ["var s: range = 1"] "ambiguousCall"
#guard prints ["var r: range = range(3)", "print(r.x)"] ["3"]
  ["@fieldwise_init", "struct range:", "    var x: Int"]
#guard rejects ["var f = range"] "ambiguousCall"

-- The target's own subexpressions are typed before a missing member
-- or a restriction on mutability. Check ordinary collections too.
#guard rejects ["var xs = [1]", "ref y = xs[missing].bad[0]"] "unknownVariable"
#guard rejects ["var xs: List[Int] = [1]", "ref y = xs[missing].bad[0]"] "unknownVariable"
#guard rejects ["var rs = [range(3)]", "ref y = rs[missing].bad[0]"] "unknownVariable"
#guard rejects ["var r = range(3)", "ref y = r[missing].bad[0]"] "unknownVariable"
#guard rejects ["var r = range(3)", "ref y = r[0].bad[missing]"] "unknownAttribute"

-- A copied range has independent storage. A copied integer is held as a
-- temporary of its own (#124, #1594).
#guard prints ["var rs = [range(3)]", "ref x = rs[0].copy()", "x = range(6)",
  "print(x.end, rs[0].end)"] ["6 3"]
private def integerCopy (e : String) : Option Outcome :=
  result ["var r = range(3)", "var n = 1", "ref x = " ++ e ++ ".copy()", "print(x)"]

#guard integerCopy "r[1]" == some (.finished ["1"])
#guard integerCopy "r[1][0]" == integerCopy "r[1]"
#guard integerCopy "r.end" == some (.finished ["3"])
#guard integerCopy "n" == some (.finished ["1"])
#guard outside ["var r = range(3)", "print(r.copy().end)"] 2
#guard outside ["var r = range(3)", "print(r.copy()[0])"] 2

-- The receiver of a named initializer can die unused.
private def rechecks (body : List String) : Bool :=
  match (parseSubset (program body)).toOption.bind SourceProgram.ofCore? with
  | none => false
  | some p => (checkSource p).toOption.any fun ir => (checkElaborated ir).isOk

#guard rechecks ["var r = range(3)", "var s = r.__init__(5)", "print(s.end)"]
#guard rechecks ["var rs = [range(3)]", "var s = rs[0].__init__(5)", "print(s.end)"]
#guard rechecks ["var r = range(3)", "for i in r: print(i)", "print(r.curr)"]
#guard rechecks ["var r = range(1, 5, 2)", "r.start += 1", "print(List[Int](r))"]

-- An expression with the shape of a type application is a subscript
-- of the range called List or Array. An annotation keeps its name error.
#guard rejects ["var List = range(5)", "var xs = List[Int]()"] "typeMismatch"
#guard rejects ["var List = range(5)", "var x = List[NoSuchType]()"] "unknownVariable"
#guard rejects ["var List = range(5)", "var i = 0", "var x = List[i]()"] "missingMethod"
#guard rejects ["var Array = range(5)", "var xs = Array[Int, 1]()"] "arityMismatch"
#guard rejects ["var r = range(5)", "ref List = r", "var x = List[Int](1)"] "typeMismatch"
#guard rejects ["var Array = range(5)", "var List = True", "var x = List[Array[Int, 2]]()"] "notAList"
#guard rejects ["var Array = range(5)", "var List = True", "var x: List[Array[Int, 2]]"]
  "notAList"
#guard rejects ["var List = range(5)", "var xs: List[Int]"] "typeMismatch"
#guard rejects ["var List = range(5)", "var x: List[NoSuchType]"] "unknownVariable"
#guard rejects ["var Array = range(5)", "var xs: Array[Int, 1] = [1]"] "arityMismatch"
#guard prints ["var Array = range(5)", "var xs = [1]", "print(Array.end, xs[0])"] ["5 1"]
-- Unresolved local declarations still hide names.
#guard outside ["ref range = nope", "for i in range(3): pass"] 2
#guard rejects ["var r = range(3)", "ref len = nope", "print(len(r))"] "unknownVariable"
#guard rejects ["var r = range(3)", "print(next(r))"] "raisingCall"
#guard prints ["var r = range(3)", "var s = iter(r)"] []
#guard rejects ["print(next(range(3)))"] "immutablePlace"
#guard rejects ["var r = range(3)", "var next = 9", "print(next(r))"] "missingMethod"
#guard rejects ["var r = range(3)", "print(iter(r))"] "typeMismatch"
  ["def iter(i: Int) -> Int:", "    return i"]

-- `range` names overloaded functions, so it is no type of a parameter, as it is
-- none of a variable, whatever the argument (#239).
private def first := ["def first(r: range) -> Int:", "    return 3"]

#guard rejects ["print(first(range(3)))"] "ambiguousCall" first
#guard rejects ["var r = range(3)", "print(first(r.__iter__()))"] "ambiguousCall" first
#guard rejects ["print(first(1))"] "ambiguousCall" first
#guard rejects ["print(first(bad, 1))"] "ambiguousCall"
  ["def first(i: Int, r: range) -> Int:", "    return i"]
#guard prints ["print(first(range(3)))"] ["3"]
  (["@fieldwise_init", "struct range:", "    var i: Int"] ++ first)
#guard rejects ["var r = range(4)", "var bump = 0", "bump(r.end)"] "missingMethod" bump

-- A copied range and a successful list search use fresh mutable
-- storage. A ref that names either is still a ref in an annotation.
#guard ((parseSubset ("def main() raises:\n    var xs: List[Int] = [3, 5]\n" ++
  "    var r = range(xs.index(5).copy())\n    print(r.end)")).toOption.map (run · 10000)) ==
  some (.finished ["1"])
#guard prints ["var xs: List[Int] = [3, 5]", "try:", "    var r = range(xs.index(7).copy())",
  "    print(r.end)", "except err:", "    print(err)", "print(xs)"]
  ["ValueError: Given element is not in list", "[3, 5]"]
#guard rejects ["var r = range(5)", "ref List = r.copy()", "var a: Array[List[Bool], 1]"]
  "valueAsType"
#guard rejects ["var r = range(5)", "ref Array = r.copy()", "var a: Array[Bool, 1]"]
  "valueAsType"

-- A call with the wrong arity does not supply a receiver (#206).
#guard rejects ["print(range().end)"] "noMatchingInit"
#guard rejects ["print(range(1, 2, 3, 4).idx)"] "noMatchingInit"
#guard prints ["print(range(1, 2, 3).idx)"] ["0"]
#guard rejects ["print(range().dtype)"] "noMatchingInit"
#guard rejects ["print(range().__len__())"] "noMatchingInit"
#guard rejects ["print(len(range()))"] "noMatchingInit"
#guard rejects ["var r = range()", "print(r[0])"] "noMatchingInit"
#guard rejects ["var r = range()", "ref s = r[::2]"] "noMatchingInit"
#guard rejects ["var r = range()", "ref a = r", "ref s = a[::2]"] "noMatchingInit"
#guard rejects ["var r = range()", "var a = [r]", "ref s = a[0][::2]"] "noMatchingInit"
#guard rejects ["var r = range()", "ref s = r.__iter__()[::2]"] "noMatchingInit"
#guard prints ["var a: List[Int] = [1, 2, 3]", "ref s = a[::2]", "print(len(s))"] ["2"]
#guard outside ["var a = [1]", "ref s = a[::2]"] 2
#guard outside ["var a = 1", "ref s = a[::2]"] 2
#guard outside ["var a = missing", "ref s = a[::2]"] 2
#guard rejects ["var r = range(5)", "print(len(r.__init__()))"] "noMatchingMethod"
#guard rejects ["var r = range(1, 5)", "var bad = r.__init__()", "print(len(bad))"]
  "noMatchingMethod"
#guard rejects ["var r = range(1, 5, 2)", "var bad = r.__iter__(1)", "print(len(bad))"]
  "arityMismatch"
#guard rejects ["var r = range(1, 5, 2)", "for i in r.__init__(): pass"] "noMatchingMethod"
#guard rejects ["var r = range(5)", "for i in r.__iter__(1): pass"] "arityMismatch"
#guard prints ["var r = range(1, 5, 2)", "print(len(r.__init__(1, 2, 3, 4)))"] ["0"]
#guard outside ["var r = range(1, 5, 2)", "print(reversed(r.__init__(1, 2, 3, 4)))"] 2
#guard rejects ["var r = range(1, 2, 3, 4)", "print(iter(r))"] "noMatchingInit"
#guard rejects ["var r = range()", "var s = r", "print(len(s))"] "noMatchingInit"
#guard rejects ["var r = range()", "ref s = r", "print(s.__next__())"] "noMatchingInit"
#guard rejects ["var r = range()", "var a = [r]", "print(len(a[0]))"] "noMatchingInit"
#guard rejects ["var r = range()", "ref s = r", "for x in s: print(x)"] "noMatchingInit"
#guard rejects ["var r = range()", "var a = [r]", "for x in a[0]: pass"] "noMatchingInit"
#guard rejects ["var r = range()", "for x in List[Int](r): pass"] "noMatchingInit"
#guard rejects ["var r = range()", "var s = range(3)", "print(len(s))"] "noMatchingInit"
#guard rejects ["var r = range()", "var s = range(3)", "print(reversed(s))"] "noMatchingInit"
#guard rejects ["var s = range(3)", "print(reversed(s))"] "notPrintable"

-- Iterator calls type their arguments before checking for a mutable
-- place or permission to raise. The value that `reversed` gives stays
-- outside the subset.
#guard rejects ["print(iter(range()))"] "noMatchingInit"
#guard rejects ["print(next(range()))"] "noMatchingInit"
#guard rejects ["print(iter(range(1, 2, 3, 4)))"] "noMatchingInit"
#guard rejects ["print(next(range(1, 2, 3, 4)))"] "noMatchingInit"
#guard rejects ["print(reversed(range()))"] "noMatchingInit"
#guard rejects ["var r = range(5)", "_ = iter(r.__iter__(1))"] "arityMismatch"
#guard rejects ["var r = range(5)", "_ = next(r.__init__())"] "noMatchingMethod"
#guard rejects ["var r = range(5)", "_ = reversed(r.__init__())"] "noMatchingMethod"
#guard rejects ["var r = range(5)", "var bad = r.__iter__(1)", "_ = next(bad)"] "arityMismatch"
#guard rejects ["var r = range()", "_ = iter(r.__iter__())"] "noMatchingInit"
#guard rejects ["var r = range(5)", "print(iter(r.__init__()))"] "noMatchingMethod"
  ["def iter(i: Int) -> Int:", "    return i"]
#guard rejects ["var r = range(5)", "var next = 7", "_ = next(r.__iter__(1))"] "arityMismatch"
#guard rejects ["var r = range()", "print(next(r))"] "noMatchingInit"
#guard rejects ["print(iter(range()))"] "noMatchingInit" ["def iter(i: Int) -> Int:", "    return i"]
#guard rejects ["var next = 7", "print(next(range()))"] "noMatchingInit"

-- Ordinary reads of an unstrided field include generic read arguments.
#guard prints ["var r = range(5)", "var xs: List[Int] = []", "xs.resize(1, r.end)",
  "print(xs, r.end)"] ["[5] 5"]
#guard prints ["var r = range(1)", "var xs: List[Int] = [3, 4]",
  "print(xs.unsafe_get(r.end), r.end)"] ["4 1"]

-- A plain receiver supplies the type for an initializer, even when
-- the array from which the receiver was borrowed has been moved.
#guard prints ["var rs = [range(3)]", "ref r = rs[0]", "var moved = rs^",
  "var fresh = r.__init__(5)", "print(fresh.end, moved[0].end)"] ["5 3"]
#guard prints ["var rs = [range(3)]", "ref r = rs[0]", "var moved = rs^",
  "var fresh = r^.__init__(5)", "print(fresh.end, moved[0].end)"] ["5 3"]
#guard rejects ["var rs = [range(3)]", "var moved = rs^",
  "var fresh = rs[0].__init__(5)", "print(fresh.end, moved[0].end)"] "uninitializedUse"
#guard rejects ["var rs = [range(3)]", "var moved = rs^",
  "var fresh = rs[0]^.__init__(5)", "print(fresh.end, moved[0].end)"] "uninitializedUse"

-- List constructors allocate one slot per element. A named constructor
-- starts from the new length, independent of the receiver's reserve.
#guard prints ["var r = range(0)", "var xs = List[Int](r)",
  "print(xs, xs.capacity(), xs.byte_length())", "xs.append(13)",
  "print(xs, xs.capacity(), xs.byte_length())"] ["[] 0 0", "[13] 1 8"]
#guard prints ["var r = range(2, 14, 3)", "var xs = List[Int](r)", "xs.reserve(8)",
  "var ys = xs.__init__(r)", "print(ys.capacity(), xs.capacity())"] ["4 8"]

-- Reading a range element gives an integer value, including through
-- an ordinary alias or an array of ranges.
#guard prints ["var r = range(4)", "print(r[1])"] ["1"]
#guard prints ["var r = range(4)", "print(r.__getitem__(1))"] ["1"]
#guard rejects ["var r = range(4)", "r[0] = 3"] "immutablePlace"
#guard rejects ["var r = range(4)", "ref x = r[1]"] "escapingReference"
#guard rejects ["var r = range(4)", "bump(r[1][0])"] "immutablePlace" bump
#guard prints ["var r = range(4)", "ref s = r", "print(s[1]^)"] ["1"]
#guard rejects ["var r = range(4)", "print(r[::2])"] "typeMismatch"
#guard rejects ["var r = range(4)", "r[1:3] = [1, 2]"] "typeMismatch"
#guard prints ["var rs = [range(4)]", "print(rs[0][1])"] ["1"]
#guard prints ["var rs = [range(4)]", "print(rs[0].end)"] ["4"]
#guard prints ["var a = [[[range(2, 8, 2)]]]", "print(a[0][0][0][1])"] ["4"]
#guard prints ["var a = [[[3]]]", "print(a[0][0][0][0])"] ["3"]
#guard prints ["var a = [[[range(2, 8, 2)]]]", "a[0][0][0].start = 3", "a[0][0][0].end = 10",
  "a[0][0][0].step = 3", "a[0][0][0].idx = 0", "print(a[0][0][0].start, List[Int](a[0][0][0]))"]
  ["3 [3, 6, 9]"]

end MojoGrimoireTest.Parse.RangeValues
