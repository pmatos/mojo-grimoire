import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the operators and the members of views (#1225). Each verdict is the
pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.ViewMembers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body before : List String) (raises : Bool) : Option Outcome :=
  let main := if raises then "def main() raises:" else "def main():"
  match parseSubset ("\n".intercalate (before ++
    [main, "    var xs: List[Int] = [1, 2, 3]"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) (raises := false) : Bool :=
  outcome body before raises == some (.finished out)

/-- Whether the program is rejected in `f` with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := [])
    (f : Name := "main") : Bool :=
  match outcome body before false with
  | some (.rejected r) => r.decl == f && e r.error
  | _ => false

-- Comparisons, with a view, a list, an array or a literal on either side.
#guard prints ["var a = xs[0:2]", "print(a == a, a != a, a == xs, xs == a, a == [1, 2], [1, 2] == a)"]
  ["True False False False True True"]
#guard prints ["var n: Array[Int, 3] = [1, 2, 3]", "print(n[0:] == xs, xs[0:] == n)"] ["True True"]
#guard rejects ["print(xs[0:] == 3)"] (· matches .noMatchingMethod "__eq__")
#guard rejects ["print(xs[0:] < xs[0:])"] (· matches .missingMethod ..)
#guard rejects ["var ys: List[Float64] = [1]", "print(xs[0:] == ys[0:])"]
  (· matches .noMatchingMethod "__eq__")

-- Its truth value is whether it has elements.
#guard prints ["print(not xs[3:], Bool(xs[0:]))", "if xs[3:]:", "    print(1)", "else:",
  "    print(2)"] ["True True", "2"]

-- The members that change elements.
#guard prints ["xs[1:].fill(7)", "print(xs)", "xs[0:2].reverse()", "print(xs)"]
  ["[1, 7, 7]", "[7, 1, 7]"]
#guard prints ["var ys: List[Int] = [8, 9]", "xs[1:].copy_from(ys)", "ys[0:].copy_from([4, 5])",
  "print(xs, ys)"] ["[1, 8, 9] [4, 5]"]
#guard prints ["xs[0:].swap_elements(0, 2)", "print(xs, xs[1:].__contains__(1))"]
  ["[3, 2, 1] True"] (raises := true)
#guard rejects ["xs[0:].swap_elements(0, 2)"] (· matches .raisingCall ..)
#guard rejects ["xs[0:].fill(xs[1])"] (· matches .argumentExclusivity ..)
#guard rejects ["xs[0:1].copy_from(xs[1:2])"] (· matches .argumentExclusivity ..)
#guard rejects ["xs[0:].append(1)"] (· matches .unknownAttribute ..)
#guard rejects ["var f = xs[0:].reverse"] (· matches .unsupportedBoundMethod _)
#guard rejects ["var ys: List[Bool] = [True]", "ys[0:].reverse()"] (· matches .typeMismatch ..)
#guard rejects ["f(xs)"] (· matches .violatedConstraint ..)
  ["def f(xs: List[Int]):", "    xs[0:].fill(1)"] (f := "f")
#guard rejects ["f(xs)"] (· matches .typeMismatch ..)
  ["def f(xs: List[Int]):", "    xs[0:].reverse()"] (f := "f")

-- A new element invalidates what refers into the old one, but not a
-- reference to the element itself.
#guard prints ["ref r = xs[0]", "xs[0:].fill(3)", "print(r)"] ["3"]
#guard rejects ["var ys: List[List[Int]] = [[1], [2]]", "ref r = ys[0][0]", "ys[0:].fill([5])",
  "print(r)"] (· matches .invalidatedReference ..)

private def elements : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int", "    def __init__(out self, n: Int):",
   "        self.n = n", "    def __init__(out self, *, copy: Self):",
   "        print(\"copy\", copy.n)", "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]

-- Each element is destroyed before the copy that takes its place is made.
#guard prints ["var ys: List[T] = [T(1), T(2)]", "ys[0:].fill(T(5))", "print(\"t\")", "print(ys[0].n)"]
  ["del 1", "copy 5", "del 2", "copy 5", "del 5", "t", "105", "del 105", "del 105"] elements

end MojoGrimoireTest.Parse.ViewMembers
