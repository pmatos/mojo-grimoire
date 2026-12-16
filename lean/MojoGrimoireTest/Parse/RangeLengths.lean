import MojoGrimoireTest.Parse.RangeProgram

/-!
Lengths of live range values (#239). All the wide cases run with the
ordinary test budget. No materialization or iteration is needed to count.
-/

namespace MojoGrimoireTest.Parse.RangeLengths

open MojoGrimoireTest.Parse.RangeProgram

-- A length is a fresh Int value. Mutating a range changes later
-- observations, but leaves a saved length and iterator untouched.
#guard roundTrip ["var r = range(-2, 5, 2)", "print(len(r), next(r), r.__len__())"] true
#guard prints ["var r = range(5, -2, -2)", "var n: Int = r.__len__()", "var saved = iter(r)",
  "ref alias = r", "print(len(alias), next(r), len(alias), r.__len__())",
  "alias.start = -2", "print(n, len(r), saved.__len__(), len(List[Int](alias)))"]
  ["4 5 3 3", "4 0 4 0"] (raises := true)
#guard prints ["var r = range(3)", "print(len(iter(r)), len(r.__iter__()), len(r.copy()))"]
  ["3 3 3"]
#guard prints ["var r = range(2, 6)", "print(len(r), add(r.end), r.__len__(), r.end)",
  "print(len(range(r.start, add(r.start))), r.start)", "print(len(r^), r^.__len__(), len(r))"]
  ["4 8 6 8", "0 4", "4 4 4"]
  ["def add(mut a: Int) -> Int:", "    a += 2", "    return a"]
#guard prints ["var which = range(2)", "var xs = [range(3), range(7)]",
  "print(xs[next(which)].__len__(), len(xs[next(which)]))", "print(len(which))"]
  ["3 7", "0"] (raises := true)
-- The inferred array can be indexed in a range loop. A loop directly
-- over an array still stops at the loop header, before either length.
#guard outside ["var rs = [range(3), range(6)]", "for x in rs: print(len(x), x.__len__())"] 2
#guard prints ["var rs = [range(3), range(6)]", "for i in range(len(rs)):",
  "    print(len(rs[i]), rs[i].__len__())"]
  ["3 3", "6 6"]
#guard prints ["var r = range(3)", "var slots: List[Int] = [r.__len__(), len(r)]",
  "print(slots)", "var rs = [r, r]", "print(len(rs), len(rs[1]), rs[0].__len__())"]
  ["[3, 3]", "2 3 3"]

-- Neither a borrowed argument nor a direct reference binding can
-- mutate a length. Resolve the arguments before reporting a bad binding.
#guard prints ["var r = range(4)", "take(len(r))", "take(r.__len__())"] ["4", "4"]
  ["def take(ref n: Int):", "    print(n)"]
#guard ["len(r)", "r.__len__()"].all fun call =>
  rejects ["var r = range(4)", "take(" ++ call ++ ")"] "immutablePlace"
    ["def take(mut n: Int):", "    n += 1"]
#guard ["len(r)", "r.__len__()", "len(iter(r))", "len(range(1, 4))"].all fun call =>
  rejects ["var r = range(4)", "ref x = " ++ call] "escapingReference"
#guard rejects ["var r = range(4)", "ref n = len(r, 1)"] "noMatchingInit"
#guard rejects ["var r = range(4)", "ref n = r.__len__(1)"] "arityMismatch"
#guard rejects ["var r = range(4)", "ref n = len(r, missing)"] "unknownVariable"
#guard rejects ["var r = range(4)", "ref n = r.__len__(missing)"] "unknownVariable"
#guard rejects ["var r = range(4)", "var b: Bool = r.__len__()"] "typeMismatch"
#guard rejects ["var b: Bool = len(range(3))"] "typeMismatch"
#guard rejects ["var r = range(True)", "print(len(r))"] "violatedConstraint"
#guard rejects ["var r = range(True)", "print(r.__len__())"] "violatedConstraint"
#guard rejects ["var r = range(3)", "r.__len__ = 2"] "immutablePlace"
#guard rejects ["var r = range(3)", "print(len(r, ghost))"] "unknownVariable"
#guard outside ["var r = range(3)", "print(len(r)[0])"] 2

-- The zero step on construction is normalized. A subsequent field
-- write can make next repeat forever, even though length reports zero.
#guard prints ["var r = range(6, 8, 0)", "print(len(r), r.__len__(), r.start, r.end, r.step)",
  "r.end = 3", "print(len(r), r.__len__())"] ["0 0 0 0 1", "3 3"]
#guard prints ["var r = range(6, 1, -2)", "r.step = 0", "print(len(r), r.__len__())",
  "print(next(r), r.__next__(), r.start, len(r))", "r.step = -1", "print(r.__len__())"]
  ["0 0", "6 6 6 0", "5"] (raises := true)
#guard prints ["var r = range(7, -2, -2)", "r.idx = -1", "print(len(r), r.__len__())",
  "r.idx = 0", "print(len(r), r.__len__())"] ["0 0", "5 5"]
#guard prints ["print(len(range(1, 100, -1)), len(range(100, 1, 1)), len(range(-7)), len(range(2, 1)))"]
  ["0 0 0 0"]

private def hi := "9223372036854775807"
private def lo := "-9223372036854775808"
private def lengths := "print(len(r), r.__len__())"
private def maxLengths := hi ++ " " ++ hi

-- D-0008. The pin prints counts 1, -1, 1, 0 for both calls.
-- Independent next calls demonstrate the three elements that remain.
private def wide := s!"var r = range({lo}, {hi}, {hi})"
private def trace := ["3 3", lo, "2 2", "-1", "1 1", "9223372036854775806", "0 0"]
#guard prints [wide, lengths, "for i in range(3):", "    print(next(r))", "    " ++ lengths]
  trace (raises := true)
#guard prints [wide, lengths, "print(next(r))", lengths, "print(r.__next__())", lengths,
  "print(next(r))", lengths] trace (raises := true)
#guard prints [s!"var r = range({hi}, {lo}, {lo})", lengths, "print(next(r))", lengths,
  "print(next(r))", lengths] ["2 2", hi, "1 1", "-1", "0 0"] (raises := true)
#guard prints [s!"var r = range(-1, {hi}, {hi})", lengths, "print(next(r))", lengths,
  "print(next(r))", lengths] ["2 2", "-1", "1 1", "9223372036854775806", "0 0"] (raises := true)
#guard prints [s!"print(len(range({lo}, {hi}, 3)), len(range({hi}, {lo}, -3)))"]
  ["6148914691236517205 6148914691236517205"]

-- A final strided step that overflows the signed lane sets idx.
#guard prints [s!"var r = range(9223372036854775806, {hi}, 3)", lengths,
  "print(next(r), r.idx)", lengths] ["1 1", "9223372036854775806 1", "0 0"] (raises := true)

-- An initially unrepresentable count can become representable after a
-- step or two. In the two cases with stride magnitude 2 the pin then
-- gives 2 and 3. Both actual counts fit, so D-0008 applies immediately.
private def afterSteps (setup : List String) (first second : String) : Bool :=
  prints (setup ++ ["print(next(r))", lengths, "print(next(r))", lengths])
    [first, maxLengths, second,
      "9223372036854775806 9223372036854775806"] (raises := true)

#guard afterSteps ["var r = range(7)", "r.curr = -1", "r.end = " ++ hi] "-1" "0"
#guard afterSteps [s!"var r = range(-1, {hi})"] "-1" "0"
#guard afterSteps [s!"var r = range(-1, {hi}, 1)"] "-1" "0"
#guard afterSteps [s!"var r = range(-2, {hi}, 1)", "_ = next(r)"] "-1" "0"
#guard afterSteps [s!"var r = range({lo}, {hi}, 2)"] lo "-9223372036854775806"
#guard afterSteps [s!"var r = range({hi}, {lo}, -2)"] hi "9223372036854775805"

-- A length observes a cursor only on paths that reach the call.
-- These getter controls follow ordinary builds, including when a
-- checked build would assert on a getter's internal length (#239).
#guard [s!"var r = range(-1, {hi})", s!"var r = range(-1, {hi}, 1)"].all fun setup =>
  prints [setup, "if r.end < 0: print(r.__len__())", "print(r[0], r[1])",
    "print(next(r))", lengths] ["-1 0", "-1", maxLengths] (raises := true)
#guard prints ["var r = range(7)", "r.curr = -1", "r.end = " ++ hi, "print(r[0], r[1])",
  "print(next(r))", lengths] ["0 1", "-1", maxLengths] (raises := true)
#guard prints [s!"var r = range(-1, {hi}, 1)", "var none = range(0)", "try:",
  "    print(next(none), len(r))", "except err:", "    print(err, next(r))",
  "finally:", "    " ++ lengths] ["StopIteration -1", maxLengths] (raises := true)
#guard prints [s!"var r = range(-1, {hi})", "var use_length = False",
  "print(use_length and len(r) == 1, (not use_length) or r.__len__() == 2)",
  "print(next(r))", lengths] ["False True", "-1", maxLengths] (raises := true)

-- Only evaluating a length above Int.MAX leaves the subset. No
-- exception or other transfer can turn that into a Mojo result.
#guard result [s!"var r = range(-1, {hi})", "print(7)", "try:", "    print(len(r))",
  "except err:", "    print(err)", "finally:", "    print(9)"] ==
  some (.outside "a range length above Int.MAX" ["7"])
#guard result [s!"var r = range(-2, {hi}, 1)", "print(next(r))", "for i in range(1):",
  "    print(r.__len__())", "    break"] (raises := true) ==
  some (.outside "a range length above Int.MAX" ["-2"])
#guard result ["print(f())"]
  ["def f() -> Int:", "    try: return 1", "    finally:",
   s!"        return len(range(-1, {hi}))"] ==
  some (.outside "a range length above Int.MAX" [])
#guard rejects [s!"print(len(range(-1, {hi})))", "print(unknown)"] "unknownVariable"
#guard outside [s!"print(len(range(-1, {hi})))", "var r = reversed(range(2))"] 2

end MojoGrimoireTest.Parse.RangeLengths
