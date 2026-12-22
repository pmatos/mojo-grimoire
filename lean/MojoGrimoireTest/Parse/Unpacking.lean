import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of unpacking (#1332): a pattern on the left of `=` and of a `for`, what
it moves and copies, what dies when, and its errors; and of loops over
arrays. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/tuples/` and `tests/sweep/destruction/` record it.
-/

namespace MojoGrimoireTest.Parse.Unpacking

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies and its death,
`M` its death, and `M` cannot be copied. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "@fieldwise_init", "struct M(Movable):", "    var n: Int",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def take(var m: M):", "    print(\"take\", m.n)"]

/-- The source of `pre` and a `main` whose body is `body`. -/
private def source (body : List String) : String :=
  "\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·))

/-- Parses and runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse (source body) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for a `main` whose body is `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match parse (source body) with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- New names, places, nested patterns and `_`.
#guard runMain ["var a, b = 1, 2", "a, b = b, a", "print(a, b)"] == some (.finished ["2 1"])
#guard runMain ["var (a, (b, _)) = (1, (2, 3))", "print(a, b)"] == some (.finished ["1 2"])
#guard runMain ["var xs = [1, 2, 3]", "xs[0], xs[2] = xs[2], xs[0]", "print(xs)"] ==
  some (.finished ["[3, 2, 1]"])

-- An operator after a pattern applies to the tuple, which has none.
#guard (rejection ["var a = 1", "var b = 2", "a, b += 1", "print(a, b)"]).isSome

-- The elements of a value move, and those of a place are copied.
#guard runMain ["var a, b = (T(1), T(2))", "print(a.n, b.n)"] ==
  some (.finished ["1 2", "del 2", "del 1"])
#guard runMain ["var t = (T(1), T(2))", "var a, b = t", "print(a.n)", "print(t[0].n)"] ==
  some (.finished ["copy 1", "101", "del 101", "1", "del 1", "del 2"])
#guard (rejection ["var t = (M(1), M(2))", "var a, b = t", "print(a.n, b.n)"]) matches
  some (.implicitCopy ..)

-- A literal of places is read as a place.
#guard runMain ["var x = T(1)", "var y = T(2)", "var a, b = (x, y)", "print(a.n, b.n)"] ==
  some (.finished ["copy 1", "copy 2", "del 1", "del 2", "101 102", "del 102", "del 101"])

-- A name that nothing reads, and `_`, die once all are stored.
#guard runMain ["var a, _ = (M(1), M(2))", "print(\"end\")"] ==
  some (.finished ["del 1", "del 2", "end"])

-- Another count of names, and a value that is no tuple.
#guard (rejection ["var a, b = (1, 2, 3)", "print(a, b)"]) matches some (.invalidType ..)
#guard (rejection ["var a, b = 1", "print(a, b)"]) matches some (.typeMismatch ..)
#guard (rejection ["var a = 0", "var b = 0", "a, b = (1, 2, 3)", "print(a, b)"]) matches
  some (.typeMismatch ..)

-- A `for` binds references to the elements; `for var` moves them out of a
-- transferred list.
#guard runMain ["var xs = [(T(1), 2), (T(3), 4)]", "for a, b in xs:", "    print(a.n, b)",
  "print(len(xs))"] ==
  some (.finished ["1 2", "3 4", "del 1", "del 3", "2"])
#guard runMain ["var xs: List[Tuple[M, M]] = []", "xs.append((M(1), M(2)))",
  "for var a, b in xs^:", "    take(a^)", "    print(b.n)"] ==
  some (.finished ["take 1", "del 1", "2", "del 2"])
#guard (rejection ["var xs: List[Tuple[M, M]] = []", "xs.append((M(1), M(2)))",
  "for a, b in xs^:", "    take(a^)", "    print(b.n)"]) matches some (.transferFromElement ..)

-- A comma may follow the last part, but not the last one of a `for` without parentheses.
#guard runMain ["var a, b, = (1, 2)", "print(a, b)", "a, = (3,)", "print(a)",
  "for (c, d,) in [(4, 5)]:", "    print(c, d)"] == some (.finished ["1 2", "3", "4 5"])
#guard runMain ["for a, b, in [(1, 2)]:", "    print(a, b)"] == none

-- Loops over arrays.
#guard runMain ["var xs = [1, 2]", "for ref x in xs:", "    x += 1", "for var x in xs:",
  "    x += 1", "    print(x)", "for x in xs^:", "    print(x)", "for x in [7]:", "    print(x)"] ==
  some (.finished ["3", "4", "2", "3", "7"])
#guard (rejection ["var xs = [1, 2]", "for x in xs:", "    x = 3", "    print(x)"]) matches
  some (.immutablePlace ..)

/-- Whether the raw program of `body` prints to a text that parses to it. -/
private def printsBack (body : List String) : Bool :=
  match parseRaw (source body) with
  | .ok prog => prog.printable && prog.roundTrips
  | .error _ => false

-- A pattern prints as it is written.
#guard printsBack ["var a, (b, _): Tuple[Int, Tuple[Int, Int]] = (1, (2, 3))", "a, b = b, a",
  "for var x, y in [(a, b)]:", "    print(x, y)", "for x, (y, z) in [(a, (b, b))]:",
  "    print(x, y, z)"]

end MojoGrimoireTest.Parse.Unpacking
