import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of iterators that a variable holds (#1825). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/iterator-values/` records it.
-/

namespace MojoGrimoireTest.Parse.IteratorValues

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a `main` of the lines `body` does; `none` when it is not read. -/
private def runMain (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ("def main() raises:" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 1000000)
  | .error _ => none

/-- What a `main` prints that starts with a list `xs` of numbers and goes on with the lines `body`. -/
private def printed (body : List String) : Option (List String) :=
  match runMain ("var xs: List[Int] = [5, 6, 7]" :: body) with
  | some (.finished ls) => some ls
  | _ => none

/-- The error that rejects such a `main`. -/
private def rejection (body : List String) : Option CheckError :=
  match runMain ("var xs: List[Int] = [5, 6, 7]" :: body) with
  | some (.rejected r) => some r.error
  | _ => none

-- An iterator remembers where it is, and a loop over its name walks a copy.
#guard printed ["var it = enumerate(xs)", "_ = next(it)", "for i, x in it: print(i, x)", "print(next(it)[1])"] ==
  some ["1 6", "2 7", "6"]
-- It takes the length of the list when it is made, and sees what an element becomes.
#guard printed ["var it = iter(xs)", "xs[0] = 9", "xs.append(8)", "print(List(it))"] == some ["[9, 6, 7]"]
-- `__next__` gives a reference, and `next` a copy.
#guard printed ["var it = iter(xs)", "ref a = it.__next__()", "a += 1", "print(xs)"] == some ["[6, 6, 7]"]
#guard printed ["var it = iter(xs)", "ref a = next(it)", "a += 1", "print(a, xs)"] == some ["6 [5, 6, 7]"]
-- `reversed` of a range has fields of its own.
#guard printed ["var r = reversed(range(2, 11, 3))", "print(r.start, r.end, r.step, len(r))"] == some ["8 2 3 3"]

-- One that owns its elements is not copied, and the iterators of two lists have two types.
#guard rejection ["var it = enumerate(xs^)", "for p in it: print(p[0])"] matches some (.implicitCopy ..)
#guard rejection ["var ys = xs.copy()", "var it = iter(xs)", "it = iter(ys)"] matches some (.typeMismatch ..)
-- `next` asks for an iterator that may change.
#guard rejection ["print(next(iter(xs)))"] matches some (.immutablePlace _)

-- What becomes of an iterator that a function is given. A copy has 100 more than its original.
private def tracked (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (["struct T(ImplicitlyCopyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", copy.n)",
    "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n",
    "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
    "from std.itertools import repeat", "def main() raises:"] ++ body.map ("    " ++ ·)))).toOption.map (run · 1000000)

-- The function that reads copies the iterator, which dies at its own last use (`e_enitrep`).
#guard tracked ["var r = repeat(T(1), times=1)", "print(\"r\")", "var it = enumerate(r)", "print(\"made\")",
    "var p = next(it)", "print(\"got\", p[1].n)"] ==
  some (.finished ["copy 1", "del 1", "r", "copy 101", "del 101", "made", "copy 201", "del 201", "got 301", "del 301"])
-- The tuple of a round dies before the copy of its part (`d_2`).
#guard tracked ["var xs: List[T] = [T(1)]", "for i, var x in enumerate(xs): print(x.n, i)", "print(\"end\")"] ==
  some (.finished ["copy 1", "copy 101", "201 0", "del 101", "del 201", "del 1", "end"])
-- One that owns its elements has no `copy` (`x_iterown_copy`).
#guard rejection ["var it = iter(xs^)", "var j = it.copy()"] matches some (.notCopyable _)

-- `take_items()` takes a pair out with each step, and meets those added later (`tk_nextend`, `tk_grow`).
#guard printed ["var d: Dict[Int, Int] = {1: 2, 3: 4}", "var it = d.take_items()", "print(len(d), next(it).key, len(d))",
  "d[5] = 6", "for e in it: print(e.key, e.value)", "print(len(d))"] == some ["2 1 1", "3 4", "5 6", "0"]
-- It counts places, so a new value for the dictionary hides the first ones (`tk_assignadd`).
#guard printed ["var d: Dict[Int, Int] = {1: 2, 3: 4}", "var it = d.take_items()", "_ = next(it)", "d = {7: 8, 9: 10}",
  "print(next(it).key, len(d))"] == some ["9 1"]
-- To make the iterator changes the dictionary (`tk_ref`), and only `copy()` copies it (`tk_copyname`).
#guard (rejection ["var d: Dict[Int, Int] = {1: 2, 3: 4}", "ref r = d[1]", "var it = d.take_items()", "print(r, next(it).key)"]) matches
  some (.invalidatedReference ..)
#guard (rejection ["var d: Dict[Int, Int] = {1: 2, 3: 4}", "var it = d.take_items()", "var jt = it", "print(next(jt).key)"]) matches
  some (.implicitCopy ..)

end MojoGrimoireTest.Parse.IteratorValues
