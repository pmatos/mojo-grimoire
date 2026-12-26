import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the types and the values of tuples (#1332): the type of a literal,
the index known when the program is compiled, the copies and the death of
the elements, comparisons and printing. Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/tuples/` and
`tests/sweep/transfers/` record it.
-/

namespace MojoGrimoireTest.Parse.Tuples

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
   "def half(t: Tuple[Int, Float64]):", "    print(t[1])",
   "def two(var a: T, var b: T):", "    print(\"two\", a.n, b.n)"]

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

-- The text of a tuple, of one element and of none, with and without
-- parentheses.
#guard runMain ["print((1, True))", "var t = 7,", "print(t, len(t))", "print(())"] ==
  some (.finished ["(1, True)", "(7,) 1", "()"])

-- The elements take the types of their places where a type is expected.
#guard runMain ["var t: Tuple[Float64, List[Int]] = (1, [2])", "print(t)"] ==
  some (.finished ["(1.0, [2])"])

-- A literal that is an argument takes the types that its elements have.
#guard (rejection ["half((1, 2))"]) matches some (.typeMismatch ..)
#guard runMain ["half((1, 2.5))"] == some (.finished ["2.5"])

-- An index is known when the program is compiled, and within the tuple.
#guard runMain ["var t = (1, 2)", "print(t[1 - 1])"] == some (.finished ["1"])
#guard (rejection ["var t = (1, 2)", "var i = 0", "print(t[i])"]) matches some (.valueAsType ..)
#guard (rejection ["var t = (1, 2)", "print(t[2])"]) matches some (.constantIndexOutOfBounds ..)
#guard (rejection ["var t = (1, 2)", "print(t[-1])"]) matches some (.negativeIndex ..)

-- The first elements that differ decide a comparison.
#guard runMain ["var t = (1, 2)", "var u = (1, 3)", "print(t == u, t < u, t >= u)"] ==
  some (.finished ["False True False"])

-- A tuple is copied as its elements are, and dies whole, first to last.
#guard runMain ["var t = (T(1), T(2))", "var u = t", "print(u, t[0])"] ==
  some (.finished ["copy 1", "copy 2", "(T101, T102) T1", "del 101", "del 102", "del 1", "del 2"])
#guard (rejection ["var t = (M(1), 2)", "var u = t", "print(u[1], t[1])"]) matches some (.implicitCopy ..)
#guard (rejection ["var t = (M(1), 2)", "print(t.copy()[1])"]).isSome

-- An element is replaced where it is, right before the new value is made.
#guard runMain ["var t = (T(1), 5)", "t[0] = T(2)", "t[1] += 1", "print(t)"] ==
  some (.finished ["del 1", "(T2, 6)", "del 2"])

-- A variable that one operation takes twice at its last use is copied once.
#guard runMain ["var x = T(1)", "two(x, x)"] ==
  some (.finished ["copy 1", "two 101 1", "del 1", "del 101"])

-- `reverse` and `concat` take the tuples and give one of their elements.
#guard runMain ["var t = (1, True, 3)", "print(t.reverse())"] == some (.finished ["(3, True, 1)"])
#guard runMain ["var t = (1, 2)", "var u = (True, T(3))", "print(t.concat(u^))"] ==
  some (.finished ["(1, 2, True, T3)", "del 3"])
#guard runMain ["var t = (T(1), 2)", "var u = t.reverse()", "print(u, t[1])"] ==
  some (.finished ["copy 1", "(2, T101) 2", "del 101", "del 1"])
#guard (rejection ["var t = (1, 2)", "print(t.reverse(1))"]) matches some (.arityMismatch ..)
#guard (rejection ["var t = (1, 2)", "print(t.concat())"]) matches some (.arityMismatch ..)

end MojoGrimoireTest.Parse.Tuples
