import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of optional values (#1332): which values become one, the tests for
`None`, references into one, the members, and the copies and the death of
what one holds. Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/optional/` records it.
-/

namespace MojoGrimoireTest.Parse.Optional

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies and its death,
and `M` cannot be copied. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable, Writable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "    def write_to(self, mut w: Some[Writer]):", "        w.write(\"T\", self.n)",
   "@fieldwise_init", "struct M(Movable):", "    var n: Int",
   "def show(o: Optional[Int]):", "    print(o)",
   "def bump(mut n: Int):", "    n += 1"]

/-- Parses and runs the program of `pre` and a `main` whose body is `body`;
a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for a `main` whose body is `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match parse ("\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- `None` and a value of the type that it holds become optional ones.
#guard runMain ["var o: Optional[Int] = 3", "var e: Optional[Int] = None", "print(o, e)",
    "show(4)", "show(None)", "var b: Optional = 5", "print(b, Optional(6), Optional[Float64](7))"] ==
  some (.finished ["3 None", "4", "None", "5 6 7.0"])

-- The value makes no other conversion on the way.
#guard (rejection ["var o: Optional[Float64] = 1", "print(o)"]) matches some (.typeMismatch ..)
#guard (rejection ["var o: Optional[List[Int]] = [1, 2]", "print(o)"]) matches some (.noMatchingInit ..)
#guard (rejection ["var o: Optional[Int, Bool] = None", "print(1)"]) matches some (.arityMismatch ..)

-- A full one is true, whatever it holds, and `is` tests only for `None`.
#guard runMain ["var o: Optional[Bool] = False", "if o:", "    print(\"full\")",
    "print(o is None, o is not None, o == None, not o)"] ==
  some (.finished ["full", "False True False False"])
#guard (rejection ["var o: Optional[Int] = 1", "print(None is o)"]) matches some (.missingMethod ..)
#guard runMain ["var o: Optional[Int] = 1", "var p: Optional[Int] = None",
    "print(o == 1, o == p, p == p, o != 2)"] == some (.finished ["True False True True"])

-- `value()` is a place, and taking the value ends the references to it.
#guard runMain ["var o: Optional[Int] = 1", "o.value() = 4", "bump(o.value())", "print(o, o.value())"] ==
  some (.finished ["5 5"])
#guard (rejection ["var o: Optional[Int] = 1", "ref r = o.value()", "var t = o.take()", "print(r, t)"])
  matches some (.invalidatedReference ..)

-- An empty one has no value, and `o[]` raises an error.
#guard runMain ["var o: Optional[Int] = None", "print(\"s\")", "print(\"t\", o.value())"] ==
  some (.failed .indexOutOfBounds ["s"])
#guard runMain ["var o: Optional[Int] = None", "try:", "    print(o[])", "except e:", "    print(\"caught\")"] ==
  some (.finished ["caught"])
#guard (rejection ["var o: Optional[Int] = 1", "print(o[])"]) matches some (.raisingCall ..)

-- What it holds is taken as a `var` parameter takes its argument, moved out
-- by `take()` and `or_else`, and dies with it.
#guard runMain ["var x = T(1)", "var o: Optional[T] = x", "print(\"m\")", "print(o)", "print(x)"] ==
  some (.finished ["copy 1", "m", "T101", "del 101", "T1", "del 1"])
#guard runMain ["var o: Optional[T] = T(1)", "var t = o.take()", "print(t)", "print(o is None)"] ==
  some (.finished ["T1", "del 1", "True"])
#guard runMain ["var o: Optional[T] = T(1)", "var t = o.or_else(T(2))", "print(t)"] ==
  some (.finished ["del 2", "T1", "del 1"])
#guard (rejection ["var o: Optional[M] = M(1)", "var p = o", "print(p.value().n, o.value().n)"])
  matches some (.implicitCopy ..)

-- `map` takes a function.
#guard (rejection ["var o: Optional[Int] = 3", "print(o.map(3))"]) matches some (.typeMismatch ..)

-- `or` and `and` with a value of the type that it holds give an optional value.
#guard runMain ["var o: Optional[Int] = None", "print(o or 77, 0 or o, 5 and o, 0 and o, (o or 4).value())"] ==
  some (.finished ["77 None None 0 4"])
#guard runMain ["var o: Optional[Int] = 1", "print(o or 2.5, o and 3)"] == some (.finished ["True 3"])

end MojoGrimoireTest.Parse.Optional
