import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `sort` (#1824) and of the types in brackets that functions of the
prelude take. Each expected outcome is the compiler's (the pinned nightly),
as `tests/sweep/sort/` and `tests/sweep/functions/` record it.
-/

namespace MojoGrimoireTest.Parse.Sort

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program of the declarations `ds` and a `main` whose body is
`body` does; `none` when it is not read. -/
private def runMain (ds body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (ds ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 1000000)
  | .error _ => none

/-- What a `main` of the lines `body` prints, after the declarations `ds`. -/
private def printed (body : List String) (ds : List String := []) : Option (List String) :=
  match runMain ds body with
  | some (.finished ls) => some ls
  | _ => none

/-- The error that rejects a `main` of the lines `body`. -/
private def rejection (body : List String) (ds : List String := []) : Option CheckError :=
  match runMain ds body with
  | some (.rejected r) => some r.error
  | _ => none

/-- Whether a `main` of the lines `body` is rejected because no overload of a
function fits. -/
private def unmatched (body : List String) (ds : List String := []) : Bool :=
  rejection body ds matches some (.noMatchingInit _)

/-- The orders of `Int`s that the tests sort by. -/
private def orders : List String :=
  ["def down(a: Int, b: Int) -> Bool:", "    return a > b",
   "def small(a: Int, b: Int8) -> Bool:", "    return True",
   "def said(a: Int, b: Int) -> Bool:", "    print(a, b)", "    return a < b",
   "def by_tens(a: Int, b: Int) -> Bool:", "    return a // 10 < b // 10"]

-- Lists, arrays, fields, and by `<` or by a function.
#guard printed ["var xs: List[Int] = [3, 1, 2]", "sort(xs)", "print(xs)"] == some ["[1, 2, 3]"]
#guard printed ["var xs: Array[Int, 4] = [4, 1, 3, 2]", "sort(xs)", "print(xs)"] == some ["[1, 2, 3, 4]"]
#guard printed ["var xs = [\"b\", \"a\", \"ab\"]", "sort(xs)", "print(xs)"] == some ["[a, ab, b]"]
#guard printed ["var xs = [3, 1, 2]", "sort(xs, down)", "print(xs)"] orders == some ["[3, 2, 1]"]
#guard printed ["var xs = List[Int]()", "sort(xs)", "print(xs)"] == some ["[]"]
-- The order of the comparisons in a short list.
#guard printed ["var xs = [3, 1, 2]", "sort(xs, said)"] orders == some ["1 3", "2 3", "2 1"]
-- A list of 32 or more, with equal elements.
#guard printed ["var xs = List[Int]()", "for i in range(70):", "    xs.append(i * 37 % 50)", "sort(xs)",
  "var ok = True", "for i in range(69):", "    if xs[i] > xs[i + 1]:", "        ok = False", "print(ok, len(xs), xs[0], xs[69])"] ==
  some ["True 70 0 49"]
-- With `stable`, equal elements keep their order.
#guard printed ["var xs = List[Int]()", "for i in range(70):", "    xs.append(i * 37 % 50)", "sort[stable=True](xs, by_tens)",
  "var ok = True", "for i in range(69):", "    if xs[i] // 10 > xs[i + 1] // 10:", "        ok = False",
  "print(ok, len(xs), xs[0], xs[1], xs[69])"] orders == some ["True 70 0 9 42"]
#guard printed ["var xs: List[Int] = [3, 1, 2]", "sort[T=Int, stable=False](cmp_fn=down, span=xs)", "print(xs)"] orders
  == some ["[3, 2, 1]"]
#guard unmatched ["var xs: List[Int] = [3, 1]", "sort[T=Int8](xs)"]
#guard unmatched ["var xs: List[Int] = [3, 1]", "sort[Int, stable=True](xs)"]
#guard unmatched ["var xs: List[Int] = [3, 1]", "sort(xs, cmp=1)"]
-- A reference to an element stays valid, and shows what is there now.
#guard printed ["var xs = [3, 1, 2]", "ref r = xs[0]", "sort(xs)", "print(r)"] == some ["1"]
#guard rejection ["var xs: List[Int] = [3, 1, 2]", "ref r = xs[0]", "xs.append(1)", "print(r)"] matches some (.invalidatedReference _)

-- What does not fit.
#guard unmatched ["sort([3, 1])"]
#guard unmatched ["var xs = [3, 1]", "sort(xs, small)"] orders
#guard unmatched ["var xs: List[List[Int]] = [[3], [1]]", "sort(xs)"]
#guard unmatched ["var xs = [3, 1]", "sort(xs, 1)"]
#guard unmatched ["var x = 1", "sort(x)"]
#guard unmatched ["sort()"]

-- A type in brackets.
#guard printed ["print(abs[Int](-3), divmod[Int](7, 2))"] == some ["3 (3, 1)"]
#guard printed ["var a = 1", "var b = 2", "swap[Int](a, b)", "print(a, b)"] == some ["2 1"]
#guard unmatched ["var xs = [3, 1]", "sort[Int](xs)"]
#guard unmatched ["print(round[Float64](3.5))"]
#guard unmatched ["print(pow[Int](7, 2))"]
#guard unmatched ["print(hex[Int](3))"]
#guard rejection ["print(abs[String](3))"] matches some (.typeMismatch ..)

end MojoGrimoireTest.Parse.Sort
