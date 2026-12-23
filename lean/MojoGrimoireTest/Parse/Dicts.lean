import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of dictionaries (#1770): the type of a literal, the methods, the
order of copies and deaths, the loops, and what is rejected. Each expected outcome is
the compiler's (the pinned nightly), as `tests/sweep/dict/` records it.
-/

namespace MojoGrimoireTest.Parse.Dicts

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its death, a copy of one adds
100 to its number, `M` cannot be copied, and `U` has no hash. -/
private def pre : List String :=
  ["struct T(Copyable, Movable, Hashable, Equatable, Writable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "struct M(Movable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "struct U:", "    var n: Int"]

/-- The program of `pre` and a `main` whose body is `body`. -/
private def program (body : List String) : Except SyntaxError Program :=
  parse ("\n".intercalate (pre ++ "def main() raises:" :: body.map ("    " ++ ·)))

/-- Runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match program body with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match program body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- Storing, reading, taking out and writing, in the order of the first stores.
#guard runMain ["var d = {1: 2, 3: 4}", "d[5] = 6", "d[1] += 10", "print(d, len(d), d[3])",
    "print(d.__contains__(3), d.pop(3), d.get(3), d.get(1, 0))"] ==
  some (.finished ["{1: 12, 3: 4, 5: 6} 3 4", "True 4 None 12"])

-- The expected type, or the first pair alone, gives the types of a literal.
#guard runMain ["var d: Dict[Int, Float64] = {1: 2}", "print(d)", "var e = {1: 2.5, 2: 1}", "print(e)"] ==
  some (.finished ["{1: 2.0}", "{1: 2.5, 2: 1.0}"])
#guard (rejection ["var d = {}"]) matches some (.invalidType ..)
#guard (rejection ["var d = {1: M(1)}"]) matches some (.noMatchingInit ..)

-- A missing key raises an error that names the type of the keys.
#guard runMain ["var d = Dict[String, Int]()", "try:", "    print(d[\"a\"])", "except e:", "    print(e)"] ==
  some (.finished ["DictKeyError[String]()"])

-- A literal copies each value twice.
#guard runMain ["var d = {1: T(1)}", "print(\"end\", len(d))"] ==
  some (.finished ["del 101", "del 1", "del 201", "end 1"])

-- The pairs die in the order of their slots.
#guard runMain ["var d = Dict[Int, T]()", "for i in range(4):", "    d[i] = T(i)", "d.clear()",
    "print(\"cleared\", len(d))"] ==
  some (.finished ["del 1", "del 2", "del 0", "del 3", "cleared 0"])

-- Two dictionaries are equal whatever the order of their pairs.
#guard runMain ["var a = {1: 2, 3: 4}", "var b = {3: 4, 1: 2}", "print(a == b, a != b, (a | {5: 6}) == b)"] ==
  some (.finished ["True False False"])

-- A loop visits the pairs in the order in which their keys were first stored.
#guard runMain ["var d = {3: \"c\", 1: \"a\"}", "d[2] = \"b\"", "_ = d.pop(1)", "d[1] = \"z\"", "for k in d:", "    print(k)",
    "for e in d.items():", "    print(e.key, e.value)", "for v in reversed(d.values()):", "    print(v)"] ==
  some (.finished ["3", "2", "1", "3 c", "2 b", "1 z", "z", "b", "c"])

-- A reference can change the values, a plain loop variable cannot.
#guard runMain ["var d = {1: 2, 3: 4}", "for ref v in d.values():", "    v += 10", "print(d)"] ==
  some (.finished ["{1: 12, 3: 14}"])
#guard (rejection ["var d = {1: 2, 3: 4}", "for v in d.values():", "    v += 10"]) matches some (.immutablePlace ..)

-- `for var` copies implicitly, which neither `T` nor a pair allows.
#guard (rejection ["var d = Dict[Int, T]()", "for var v in d.values():", "    print(v.n)"]) matches some (.implicitCopy ..)
#guard (rejection ["var d = {1: 2}", "for var e in d.items():", "    print(e.key)"]) matches some (.implicitCopy ..)

-- A loop over a transfer moves the keys out; the pairs left die with it.
#guard runMain ["var d = Dict[Int, T]()", "d[1] = T(1)", "d[2] = T(2)", "for k in d^:", "    print(k)",
    "    if k == 1:", "        break", "print(\"end\")"] ==
  some (.finished ["del 1", "1", "del 2", "end"])

-- `take_items` leaves the pairs that it did not reach in the dictionary.
#guard runMain ["var d = Dict[Int, T]()", "for i in range(3):", "    d[i] = T(i)", "for e in d.take_items():",
    "    print(e.key)", "    if e.key == 1:", "        break", "print(\"left\", len(d))", "_ = d^"] ==
  some (.finished ["0", "del 0", "1", "del 1", "left 1", "del 2"])

-- What needs a hash or copies is rejected without them.
#guard (rejection ["var d = Dict[U, Int]()"]) matches some (.typeMismatch ..)
#guard (rejection ["var d = {1: 2}", "var e = d", "print(d, e)"]) matches some (.implicitCopy ..)
#guard (rejection ["var d = Dict[Int, M]()", "var e = d.copy()"]) matches some (.violatedConstraint ..)
#guard (rejection ["var d = Dict[Int, M]()", "print(d == d)"]) matches some (.violatedConstraint ..)

end MojoGrimoireTest.Parse.Dicts
