import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of list comprehensions (#1826). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/comprehensions/` records it.
-/

namespace MojoGrimoireTest.Parse.Comprehension

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a `main` of the lines `body` does; `none` when it is not read. -/
private def runMain (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ("def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 1000000)
  | .error _ => none

/-- What a `main` of the lines `body` prints. -/
private def printed (body : List String) : Option (List String) :=
  match runMain body with
  | some (.finished ls) => some ls
  | _ => none

/-- The error that rejects a `main` of the lines `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match runMain body with
  | some (.rejected r) => some r.error
  | _ => none

-- The clauses nest in the order of the text.
#guard printed ["print([x * 2 for x in range(4)])"] == some ["[0, 2, 4, 6]"]
#guard printed ["print([x for x in range(9) if x % 2 == 0 if x > 1])"] == some ["[2, 4, 6, 8]"]
#guard printed ["print([a + b for a in [1, 2] for b in range(a)])"] == some ["[1, 2, 3]"]
#guard printed ["print([i + x for i, x in enumerate([5, 6])])"] == some ["[5, 7]"]
#guard printed ["print([a for a, _ in zip([1, 2], [3, 4]) for b, _ in zip([5, 6], [7, 8])])"] ==
  some ["[1, 1, 2, 2]"]

-- A comprehension is an expression that can stand in another.
#guard printed ["print([[i * j for j in range(3)] for i in range(2)])"] == some ["[[0, 0, 0], [0, 1, 2]]"]
#guard printed ["for v in [q + 1 for q in range(2)]: print(v)"] == some ["1", "2"]
#guard printed ["var c = True", "print([1 for _ in range(2)] if c else [2])"] == some ["[1, 1]"]

-- The names of a `for` are its own, and its iterable stands outside.
#guard printed ["var x = [1, 2]", "print([x for x in x], x)"] == some ["[1, 2] [1, 2]"]
#guard rejection ["print([x for x in range(2)])", "print(x)"] matches some (.unknownVariable _)
#guard rejection ["print([y for x in range(2)])"] matches some (.unknownVariable _)

-- The type expected of it, or that of its element.
#guard printed ["var f: List[Float64] = [1 for _ in range(2)]", "print(f)"] == some ["[1.0, 1.0]"]
#guard rejection ["var f: List[Int] = [\"a\" for _ in range(2)]"] matches some (.typeMismatch ..)
#guard rejection ["var f: Int = [1 for _ in range(2)]"] matches some (.missingMethod ..)

-- Given to a place, a comprehension empties it first and then fills it.
#guard printed ["var xs: List[Int] = [1, 2, 3]", "xs = [x + 1 for x in xs]", "print(xs)"] == some ["[]"]
#guard printed ["var xs = [1, 2]", "var ys: List[Int] = [0]", "ys = [x + len(ys) for x in xs]", "print(ys)"] == some ["[1, 3]"]
#guard printed ["var xs: List[Int] = [1, 2]", "xs = [x + 1 for x in xs] if len(xs) > 1 else [0]", "print(xs)"] == some ["[2, 3]"]

-- A place as the target, and keys that are constants.
#guard printed ["var a = [0, 0]", "print([a[0] for a[0] in range(2) for a[1] in range(2)], a)"] == some ["[0, 0, 1, 1] [1, 1]"]
#guard printed ["comptime N: Int = 3", "print({N for _ in range(2)}, {N + 1: 0 for _ in range(2)})"] == some ["{3} {4: 0}"]
#guard printed ["comptime N = 3", "print({N for _ in range(2)})"] == none

-- The print of a comprehension reads back as the same program.
#guard match parseRaw "def main():\n    print([i + x for var i, x in enumerate([5]) if i < 2 for _ in range(2)])\n" with
  | .ok p => (parseRaw (Program.print p)).toOption == some p
  | .error _ => false

end MojoGrimoireTest.Parse.Comprehension
