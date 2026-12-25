import MojoGrimoireTest.Parse.RangeProgram

/-! Explicit iteration of a stored range, including the control flow of
an empty cursor and the ordering of errors at its call sites (#239). -/

namespace MojoGrimoireTest.Parse.RangeIteration

open MojoGrimoireTest.Parse.RangeProgram

-- No inferred name or type is needed in the written calls.
#guard roundTrip ["var r = range(5)", "ref it = iter(r)",
    "for x in iter(it): print(x, next(it), r.__next__())"] (raises := true)

-- A declared function or method has its own signature and effect.
#guard result ["print(next(iter(3)))"]
    ["def iter(i: Int) -> Int:", "    return i + 2",
     "def next(i: Int) -> Int:", "    return i * 2"] == some (.finished ["10"])
#guard result ["var c = Cursor(4)", "print(c.__next__())"]
    ["@fieldwise_init", "struct Cursor:", "    var x: Int",
     "    def __next__(self) -> Int:", "        return self.x"] == some (.finished ["4"])
#guard rejects ["var r = range(2)", "var iter = True", "print(iter(r))"] "missingMethod"
#guard rejects ["var r = range(2)", "ref next = r", "print(next(r))"] "missingMethod"
#guard rejects ["var r = range(2)", "var next = 1", "ref x = next(r, 1)"] "missingMethod"

-- The range can be much longer than the budget for visiting it.
#guard result ["var r = range(-9223372036854775808, 9223372036854775807)",
  "var t = iter(r)", "print(next(t), next(t), r.start)"] (raises := true) ==
  some (.finished ["-9223372036854775808 -9223372036854775807 -9223372036854775808"])
#guard result ["var r = range(-2, -7, -9223372036854775808)", "print(next(r))",
  "print(r.start, r.idx)", "next(r)"] (raises := true) ==
  some (.failed (.raised "StopIteration") ["-2", "9223372036854775806 1"])
#guard result ["var r = range(2, 8, 2)", "r.idx = -1", "print(r.__next__())"] (raises := true) ==
  some (.failed (.raised "StopIteration") [])
#guard result ["var r = range(1, 5, 2)", "var q = r.__init__(next(r), next(r), 1)",
  "print(q.start, q.end, r.start)"] (raises := true) == some (.finished ["1 3 5"])

-- Only an ordinary alias advances the original. A bound result of the
-- free iterator or of either step has fresh, mutable storage.
#guard result ["var r = range(4)", "ref a = r^", "ref c = iter(iter(a))",
  "ref x = next(c)", "ref y = a.__next__()", "x += 2", "y += 4",
  "print(x, y, c.curr, r.curr)", "print(next(a), next(c))"] (raises := true) ==
  some (.finished ["2 4 1 1", "1 1"])
#guard result ["ref a = iter(range(3))", "print(next(a), next(a))"] (raises := true) ==
  some (.finished ["0 1"])
#guard rejects ["var r = range(2)", "ref x = r.__iter__()"] "escapingReference"
#guard rejects ["var r = range(2)", "ref x = r^.__iter__()"] "escapingReference" (raises := true)
#guard rejects ["var r = range(2)", "ref List = iter(r)", "var x: List[Int]"] "valueAsType"
#guard rejects ["var r = range(2)", "ref Array = next(r)", "var x: Array[Int, 2]"]
  "valueAsType" (raises := true)
#guard rejects ["var r = range(2)", "ref List = r.__next__()", "var x: List[Int]"]
  "valueAsType" (raises := true)

-- A field, element or method of what `iter` or `next` gives stays outside
-- the subset (#206); one of what a range's method gives is a place in a
-- temporary, which cannot be changed (#1599). An explicit source ref is
-- different.
#guard outside ["var r = range(2)", "print(iter(r).curr)"] 2 (raises := true)
#guard outside ["var r = range(2)", "print(iter(r).__next__())"] 2 (raises := true)
#guard outside ["var r = range(2)", "print(next(r).copy())"] 2 (raises := true)
#guard result ["var r = range(2)", "print(r.__next__().copy())"] (raises := true) ==
  some (.finished ["0"])
#guard rejects ["var r = range(2)", "print(r.__iter__().__next__())"] "immutablePlace"
  (raises := true)
#guard rejects ["var r = range(2)", "var f = r.__next__"] "unsupportedBoundMethod"
  (raises := true)
#guard rejects ["var r = range(2)", "var t: range = iter(r)"] "ambiguousCall" (raises := true)
#guard prints ["var r = range(2)", "var t = iter(r)", "t.curr = 1", "print(next(t), next(r))"]
  ["1 0"] (raises := true)
#guard prints ["var r = range(2)", "print(len(iter(r)))"] ["2"] (raises := true)
#guard outside ["var r = range(2)", "print(reversed(iter(r)))"] 2 (raises := true)
#guard prints ["var r = range(2)", "ref t = iter(r)", "print(t[0])"] ["0"] (raises := true)
#guard rejects ["var r = range(2)", "print(reversed(iter(r, r)))"] "noMatchingInit" (raises := true)
#guard rejects ["var r = range(2)", "print(reversed(next(r.__iter__(1), 0)))"] "arityMismatch" (raises := true)

-- Even a discarded or unreachable call requires permission to raise.
-- An enclosing handler grants it only for the protected body.
#guard rejects ["var r = range(2)", "next(r)"] "raisingCall"
#guard rejects ["var r = range(2)", "if False: r.__next__()"] "raisingCall"
#guard rejects ["var r = range(2)", "print(False and next(r))"] "raisingCall"
#guard rejects ["var r = range(2)", "try: pass", "except err: print(next(r))"] "raisingCall"
#guard rejects ["var r = range(2)", "try: print(r.__next__())", "finally: pass"] "raisingCall"
#guard result ["var r = range(1)", "print(r.__next__())", "next(r)"] (raises := true) ==
  some (.failed (.raised "StopIteration") ["0"])
#guard result ["var r = range(1)", "try:", "    next(r)", "    next(r)",
  "except e: print(e)", "finally: print(r.curr)"] ==
  some (.finished ["StopIteration", "1"])

-- The argument's own error precedes a mismatch, then mutability,
-- then the effect check, before checking the call's destination.
#guard rejects ["var r = range(2)", "print(next(r, missing))"] "unknownVariable"
#guard rejects ["var r = range(2)", "print(next(r, 1))"] "arityMismatch"
#guard rejects ["var r = range(2)", "print(r.__next__(1))"] "arityMismatch"
#guard rejects ["var r = range(2)", "print(iter(r, r))"] "noMatchingInit"
#guard rejects ["var r = range(2)", "print(next(r.__iter__()))"] "immutablePlace"
#guard rejects ["var r = range(2)", "print(next(r.copy()))"] "immutablePlace"
#guard rejects ["var r = range(2)", "print(r.curr.__next__())"] "unknownAttribute"
#guard rejects ["var r = range(2)", "print(r.__next__(), missing)"] "raisingCall"
#guard rejects ["var r = range(2)", "print(missing, r.__next__())"] "unknownVariable"
#guard rejects ["var r = range(2)", "var n: Bool = next(r)"] "raisingCall"
#guard rejects ["var r = range(2)", "var n: Bool = next(r)"] "typeMismatch" (raises := true)
#guard rejects ["_ = next()"] "arityMismatch"
#guard rejects ["_ = iter()"] "noMatchingInit"
#guard rejects ["_ = iter(True)"] "noMatchingInit"
#guard rejects ["_ = next(2)"] "immutablePlace"
#guard rejects ["var b = False", "_ = next(b)"] "typeMismatch"

-- A ref binding still resolves the call before deciding what storage
-- it can bind. A malformed operand of any type gets its own error.
#guard rejects ["ref x = next()"] "arityMismatch"
#guard rejects ["ref x = iter()"] "noMatchingInit"
#guard rejects ["var r = range(2)", "ref x = next(r, 1)"] "arityMismatch"
#guard rejects ["var r = range(2)", "ref x = iter(r, 1)"] "noMatchingInit"
#guard rejects ["var r = range(2)", "ref x = iter(r, missing)"] "unknownVariable"
#guard rejects ["ref x = next(missing)"] "unknownVariable"
#guard rejects ["var r = range(2)", "ref x = iter(r.unknown())"] "unknownAttribute"
#guard rejects ["ref x = next(range())"] "noMatchingInit"
#guard rejects ["var r = range(2)", "ref x = next(r.__iter__(1))"] "arityMismatch"
#guard rejects ["var r = range(2)", "ref x = iter(r.__next__(1))"] "arityMismatch"
#guard rejects ["var r = range(2)", "ref x = r.__next__(1)"] "arityMismatch"
#guard rejects ["var r = range(2)", "_ = iter(r.__deinit__(1))"] "arityMismatch"
#guard rejects ["var r = range(2)", "_ = next(r.__deinit__(1))"] "arityMismatch"
#guard rejects ["var r = range(2)", "ref x = next(r.__deinit__())"] "immutablePlace"
#guard rejects ["var r = range(2)", "ref x = iter(r.__deinit__())"] "noMatchingInit"
#guard rejects ["_ = iter(print(1))"] "noMatchingInit"
#guard rejects ["_ = next(print(1))"] "immutablePlace"
#guard rejects ["var q = print(1)", "_ = iter(q)"] "noMatchingInit"
#guard rejects ["var q = print(1)", "_ = next(q)"] "typeMismatch"
#guard rejects ["var xs = List[Int]()", "_ = next(xs.append(1))"] "immutablePlace"
#guard rejects ["var xs = List[Int]()", "_ = iter(xs.append(1))"] "noMatchingInit"
-- The literal `None` is a value like any other here (#1332).
#guard rejects ["_ = iter(None)"] "noMatchingInit"
#guard rejects ["_ = next(None)"] "immutablePlace"
#guard rejects ["ref x = iter(1)"] "noMatchingInit"
#guard rejects ["var r = range(2)", "print(iter(r, r).curr)"] "noMatchingInit"
#guard rejects ["var r = range(2)", "print(next(r, r).curr)"] "arityMismatch"
#guard rejects ["ref x = next(1)"] "immutablePlace"

-- A function value has the same result as a direct call, including
-- when the argument itself takes an element.
private def identityFn := ["def identity(n: Int) -> Int:", "    return n"]
#guard rejects ["var r = range(3)", "var f = identity", "_ = next(f(next(r)))"]
  "immutablePlace" identityFn (raises := true)
#guard rejects ["var r = range(3)", "var f = identity", "_ = iter(f(next(r)))"]
  "noMatchingInit" identityFn (raises := true)
#guard rejects ["var r = range(3)", "var f = identity", "_ = next(~f(next(r)))"]
  "immutablePlace" identityFn (raises := true)
#guard rejects ["var r = range(3)", "var f = identity", "_ = iter(~~f(next(r)))"]
  "noMatchingInit" identityFn (raises := true)
#guard rejects ["var f = identity", "_ = iter(~f(missing))"] "unknownVariable" identityFn

-- A malformed operand of the iterator call must be diagnosed even
-- under a constructor and in a reference binding.
private def box := ["@fieldwise_init", "struct Box:", "    var n: Int"]
#guard rejects ["var r = range(3)", "ref x = iter(Box(r.__next__(1)))"]
  "arityMismatch" box (raises := true)
#guard rejects ["var r = range(3)", "ref x = next(Box(r.__iter__(1)))"]
  "arityMismatch" box (raises := true)
#guard rejects ["var r = range(3)", "ref x = iter([r.__next__(1)])"]
  "arityMismatch" (raises := true)
#guard rejects ["var r = range(3)", "ref x = next(List[Int](r.__iter__(1)))"]
  "arityMismatch" (raises := true)
#guard rejects ["var r = range(3)", "ref x = iter([r.unknown])"] "unknownAttribute"
#guard rejects ["ref x = next(Box(missing))"] "unknownVariable" box

-- The numeric constraint is checked later than call resolution.
#guard rejects ["var r = range(True)", "print(next(r))"] "raisingCall"
#guard rejects ["var r = range(False, True)", "print(r.__next__())"] "raisingCall"
#guard rejects ["var r = range(False, True, True)", "print(next(r))"] "violatedConstraint" (raises := true)
#guard rejects ["var r = range(True)", "var s = iter(r)"] "violatedConstraint"
#guard rejects ["var r = range(True)", "var s = range(next(r))"] "violatedConstraint" (raises := true)
#guard rejects ["var r = range(True)", "var s = range(r.__next__())"] "violatedConstraint" (raises := true)
#guard rejects ["var rs = [range(True)]", "var s = range(next(rs[0]))"] "violatedConstraint" (raises := true)
#guard rejects ["var r = range(True)", "var s = range(next(r), r.end)"] "violatedConstraint" (raises := true)
#guard rejects ["var r = range(True)", "var s = range(2, next(r))"] "noMatchingInit" (raises := true)
#guard rejects ["var r = range(2, True)", "print(next(r))"] "noMatchingInit"
#guard rejects ["var r = range()", "for x in iter(r): pass"] "noMatchingInit"
#guard rejects ["var r = range(2)", "for x in iter(r.__iter__(1)): pass"] "arityMismatch"
#guard rejects ["var r = range(2)", "for x in iter(r.__iter__(1), 0): pass"] "arityMismatch"
#guard rejects ["var r = range(2)", "for x in next(r.__iter__(1), 0): pass"] "arityMismatch"
#guard rejects ["for x in iter(range(), 0): pass"] "noMatchingInit"

end MojoGrimoireTest.Parse.RangeIteration
