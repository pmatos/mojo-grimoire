import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of sets and of `in` (#1770). Each expected outcome is the compiler's
(the pinned nightly), as `tests/sweep/set/` and `tests/sweep/in-operator/`
record it.
-/

namespace MojoGrimoireTest.Parse.Sets

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `M` cannot be copied, and `C` says of
every number below its own that it contains it. -/
private def pre : List String :=
  ["struct M(Movable, Hashable, Equatable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "struct C:", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __contains__(self, x: Int) -> Bool:", "        return x < self.n"]

/-- The program of `pre` and a `main` whose body is `body`, with the import
of `Set` if `imported`. -/
private def program (body : List String) (imported : Bool) : Except SyntaxError Program :=
  parse ("\n".intercalate ((if imported then ["from std.collections import Set"] else []) ++ pre ++
    "def main() raises:" :: body.map ("    " ++ ·)))

/-- Runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) (imported := true) : Option Outcome :=
  match program body imported with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`. -/
private def rejection (body : List String) (imported := true) : Option CheckError :=
  match program body imported with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- The operators, in the order in which the elements were first stored.
#guard runMain ["var a = {1, 2, 3}", "var b = {3, 4}", "print(a | b, a & b, a - b, a ^ b)", "a &= b", "print(a, len(a))",
    "print(a <= b, a < b, a == b, {4, 3} == b)"] ==
  some (.finished ["{1, 2, 3, 4} {3} {1, 2} {1, 2, 4}", "{3} 1", "True True False True"])

-- Storing and taking out.
#guard runMain ["var s = Set[Int]()", "s.add(5)", "s.add(7)", "s.add(5)", "print(s, s.pop(), s)", "try:", "    s.remove(1)",
    "except e:", "    print(e)"] ==
  some (.finished ["{5} 7 {5}", "DictKeyError[SIMD[DType.int, 1]]()"])

-- `Set` is known only in a file that imports it; a literal needs no import.
#guard runMain ["print(len({1, 2, 1}))"] false == some (.finished ["2"])
#guard (rejection ["var s = Set([1])"] false) matches some (.unknownVariable ..)

-- A loop visits the elements in order, and a transfer moves them out.
#guard runMain ["var s = {3, 1, 2}", "for x in s:", "    print(x)", "for x in s^:", "    print(x)"] ==
  some (.finished ["3", "1", "2", "3", "1", "2"])

-- `in` on what the library has, and on a struct.
#guard runMain ["print(2 in [1, 2], 3 not in [1, 2], \"b\" in \"abc\", 1 in {1: 2}, 2 in (1, 2), 3 in 5)",
    "print(3 in C(5), not 3 in C(5), 5 in C(5) or 1 + 1 in {2})"] ==
  some (.finished ["True True True True True False", "True False True"])
#guard (rejection ["print(1 in range(3))"]) matches some (.missingMethod ..)

-- What the elements must be.
#guard (rejection ["var s = {1, 2.5}"]) matches some (.typeMismatch ..)
#guard (rejection ["var s = {M(1)}"]) matches some (.noMatchingInit ..)
#guard (rejection ["var s = Set[M]()", "print(s == s)"]) matches some (.violatedConstraint ..)
#guard (rejection ["var s = Set[M]()", "print(hash(s))"]) matches some (.typeMismatch ..)

end MojoGrimoireTest.Parse.Sets
