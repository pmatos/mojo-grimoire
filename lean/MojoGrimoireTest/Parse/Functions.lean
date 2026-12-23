import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the functions of the prelude (#1824): `min`, `max`, `abs`, `round`,
`divmod`, `pow`, `swap`, `any`, `all`, `hex`, `bin` and `oct`. Each expected
outcome is the compiler's (the pinned nightly), as `tests/sweep/functions/`
records it.
-/

namespace MojoGrimoireTest.Parse.Functions

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- A struct `C` whose copies, comparisons and deaths print. -/
private def loud : List String :=
  ["struct C(Comparable, Copyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 10", "        print(\"copy\", copy.n)",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "    def __eq__(self, other: Self) -> Bool:", "        return self.n == other.n",
   "    def __lt__(self, other: Self) -> Bool:", "        print(self.n, \"<\", other.n)",
   "        return self.n % 10 < other.n % 10"]

/-- The program of the declarations `ds` and a `main` whose body is `body`. -/
private def program (ds body : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (ds ++ "def main():" :: body.map ("    " ++ ·)))

/-- What the program of `ds` and `body` does; `none` when it is not read. -/
private def runMain (ds body : List String) : Option Outcome :=
  match program ds body with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- What a `main` of the lines `body` prints. -/
private def printed (body : List String) : Option (List String) :=
  match runMain [] body with
  | some (.finished ls) => some ls
  | _ => none

/-- The error that the checker gives for the program of `ds` and `body`. -/
private def rejection (ds body : List String) : Option CheckError :=
  match program ds body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

/-- Whether a `main` of the line `s` is rejected because no overload of a
function takes the arguments. -/
private def unmatched (s : String) : Bool := rejection [] [s] matches some (.noMatchingInit _)

/-- Whether a `main` of the lines `body` is a `typeMismatch`. -/
private def mismatched (body : List String) : Bool := rejection [] body matches some (.typeMismatch ..)

-- The type is that of the first argument, to which later ones convert.
#guard printed ["var a: Int8 = 3", "print(min(a, 300), max(2.5, 1), min(3, 1, 2))"] == some ["3 2.5 1"]
#guard unmatched "print(min(1, Int8(2)))"
#guard unmatched "print(min())"
#guard rejection [] ["var a: List[Int] = [1]", "print(max(a, a))"] matches some (.noMatchingInit _)
#guard printed ["print(max([1], [2]))"] == some ["[2]"]
#guard printed ["print(max[Float64](1, 2), min[Int8](1, 2, 3))"] == some ["2.0 1"]
-- A `min` of more than numbers is a scan: it copies the first, and each later
-- one that goes before it.
#guard runMain loud ["var a = C(2)", "var b = C(1)", "var r = min(a, b)", "print(r.n)"] ==
  some (.finished ["copy 2", "1 < 12", "del 12", "copy 1", "copy 11", "del 11", "del 1", "del 2", "21", "del 21"])
-- An overloaded function is no value.
#guard rejection [] ["var f = max"] == some (.ambiguousCall "max")
-- A function of the program hides the prelude's.
#guard runMain ["def min(a: Int, b: Int) -> Int:", "    return 7"] ["print(min(1, 2))"] == some (.finished ["7"])

-- `abs` needs `Absable`, which `Bool` lacks.
#guard printed ["print(abs(-3), abs(-2.5), abs(Int8(-128)))"] == some ["3 2.5 -128"]
#guard mismatched ["print(abs(True))"]
#guard runMain ["struct A(Absable, Movable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __abs__(self) -> Self:", "        return A(self.n + 1)"] ["print(abs(A(4)).n)"] == some (.finished ["5"])

-- `round` keeps the type; an integer rounds down.
#guard printed ["print(round(2.5), round(-3.5), round(2.675, 2))"] == some ["2.0 -4.0 2.68"]
#guard printed ["print(round(1350, -2), round(-1250, -2), round(7, 2))"] == some ["1300 -1300 7"]

-- `divmod`, with two zeros for the divisor 0.
#guard printed ["var r = divmod(-7, 2)", "var z = divmod(7, 0)", "print(r[0], r[1], z[0], z[1])"] == some ["-4 1 0 0"]
#guard printed ["var r = divmod(-7.5, 2.0)", "print(r[0], r[1])"] == some ["-4.0 0.5"]

-- `pow`, by a modulus too.
#guard printed ["print(pow(2, 10), pow(2.0, 3), pow(2, 100, 7), pow(2, -2, 5))"] == some ["1024 8.0 2 4"]
#guard runMain [] ["print(1)", "print(pow(6, -1, 9))"] == some (.failed .negativePower ["1"])

-- `swap` moves, and takes two places that cannot overlap.
#guard runMain loud ["var a = C(1)", "var b = C(2)", "swap(a, b)", "print(a.n, b.n)"] ==
  some (.finished ["2 1", "del 1", "del 2"])
#guard rejection [] ["var a = 1", "swap(a, 2)", "print(a)"] matches some (.immutablePlace _)
#guard rejection [] ["var a = 1", "swap(a, a)", "print(a)"] matches some (.argumentExclusivity ..)

-- `any` and `all` stop at the first element that decides.
#guard printed ["var xs = [0, 2, 0]", "print(any(xs), all(xs), any(range(1)), all(range(1, 3)), any(5), all(0))"] ==
  some ["True False False True True False"]
#guard unmatched "print(any(True))"
#guard unmatched "print(any(\"a\"))"

-- `hex`, `bin` and `oct` write the sign first.
#guard printed ["print(hex(255), bin(-5), oct(8), hex(True), hex(UInt8(200)))"] == some ["0xff -0b101 0o10 0x1 0xc8"]
#guard unmatched "print(hex(255, \"\"))"

-- Arguments by name.
#guard printed ["print(abs(value=-3), round(2.25, ndigits=1), divmod(denominator=2, numerator=7), pow(2, 3, mod=5))"]
  == some ["3 2.2 (3, 1) 3"]
#guard printed ["print(hex(-5, prefix=\"#\"), bin(5, prefix=\"\"), any(iterable=[False, True]), any(value=0), max(x=1))"]
  == some ["-#5 101 True False 1"]
#guard printed ["var a = 1", "var b = 2", "swap(rhs=a, lhs=b)", "print(a, b)"] == some ["2 1"]
#guard unmatched "print(hex(value=5))"
#guard unmatched "print(hex(5, \"\"))"
#guard unmatched "print(hex(5, prefix=String(\"a\")))"
#guard unmatched "print(all(value=[True]))"
#guard unmatched "print(min(x=1, y=2))"
#guard rejection [] ["print(abs(-3, value=1))"] matches some (.unexpectedKeyword _)
#guard rejection [] ["print(divmod(a=7, b=2))"] matches some (.arityMismatch ..)

end MojoGrimoireTest.Parse.Functions
