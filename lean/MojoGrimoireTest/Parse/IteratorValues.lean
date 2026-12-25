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

end MojoGrimoireTest.Parse.IteratorValues
