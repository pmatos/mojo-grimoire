import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of where the source of a copy dies among the operands of an operation
(#1592), and of copies that nothing reads (#1594). Each expected outcome is
the compiler's (the pinned nightly), as `tests/sweep/destruction/s_*` and
`tests/sweep/transfers/cu_*` record it.
-/

namespace MojoGrimoireTest.Elab.SourceDeaths

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies and its death. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def two(var a: T, var b: T):", "    print(\"two\")",
   "def num(var a: Int, var b: T):", "    print(\"num\")",
   "def lst(var a: T, b: List[T]):", "    print(\"lst\")",
   "def main():", "    var a: List[T] = [T(1)]", "    var b: List[T] = [T(2)]"]

/-- Parses and runs the program of `pre` whose `main` ends with `body`; a
syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

-- A source dies at its own copy, before the next operand is copied.
#guard runMain ["two(a[0], b[0])"] ==
  some (.finished ["copy 1", "del 1", "copy 2", "del 2", "del 102", "del 101", "two"])
#guard runMain ["var c: List[T] = [a[0], b[0]]", "print(len(c))"] ==
  some (.finished ["copy 1", "del 1", "copy 2", "del 2", "del 101", "del 102", "2"])
#guard runMain ["num(a[0].n, b[0])"] ==
  some (.finished ["del 1", "copy 2", "del 2", "del 102", "num"])

-- A later operand that reads it too keeps it alive.
#guard runMain ["two(a[0], a[0])"] ==
  some (.finished ["del 2", "copy 1", "copy 1", "del 1", "del 101", "del 101", "two"])

-- So does a `ref` into it, until the copy through that `ref`, which is a copy of it.
#guard runMain ["ref r = a[0]", "two(a[0], r)"] ==
  some (.finished ["del 2", "copy 1", "copy 1", "del 1", "del 101", "del 101", "two"])
#guard runMain ["ref r = a[0]", "two(r, b[0])"] ==
  some (.finished ["copy 1", "del 1", "copy 2", "del 2", "del 102", "del 101", "two"])
#guard runMain ["var c = T(5)", "ref r = c", "two(c, r)"] ==
  some (.finished ["del 1", "del 2", "copy 5", "copy 5", "del 5", "del 105", "del 105", "two"])
#guard runMain ["var c = T(5)", "ref r = c", "two(r, c)"] ==
  some (.finished ["del 1", "del 2", "copy 5", "del 5", "del 105", "two"])

-- So does a source before a literal, whose elements are copied later.
#guard runMain ["lst(a[0], [b[0]])"] ==
  some (.finished ["copy 1", "del 1", "copy 2", "del 2", "del 101", "lst", "del 102"])

-- A copy into a variable that nothing reads is not made.
#guard runMain ["var x = a[0]", "for var y in b:", "    print(\"in\")", "print(len(a))"] ==
  some (.finished ["in", "del 2", "del 1", "1"])

end MojoGrimoireTest.Elab.SourceDeaths
