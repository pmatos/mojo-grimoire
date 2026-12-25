import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.SubsetTyped
import MojoGrimoire.Interp.Run

/-!
Programs that use the number types (#1331): the type a literal takes, the
operators and their in-place forms, conversions, bounds and overloads, and
the errors of mixing two types. The compiler's results of the probes in
`tests/sweep/integers/` cover each type; these are the cases that a change
of one definition could break without one.
-/

namespace MojoGrimoireTest.Parse.NumberTypes

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of the program with the lines `ls`, if it parses. -/
private def ran (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate ls)).toOption.map (run · 100000)

/-- The outcome of a `main` with the statements `ls`. -/
private def main (ls : List String) : Option Outcome :=
  ran ("def main():" :: ls.map ("    " ++ ·))

private def prints (ls : List String) (out : List String) : Bool :=
  main ls == some (.finished out)

private def rejects (ls : List String) (e : CheckError) : Bool :=
  main ls == some (.rejected ⟨"main", e⟩)

private def i8 : Ty := .num (.int .int8)
private def i16 : Ty := .num (.int .int16)

-- A literal takes the type of an annotation or of the other operand, and
-- its value wraps. Between literals it is exact.
#guard prints ["var x: Int8 = 300", "print(x, x + 100, 1 - x)"] ["44 -112 -43"]
#guard prints ["var x: Int8 = (1 << 70) >> 64", "print(x, 1 << 65, 2 ** 64)"] ["64 0 0"]
#guard prints ["print(1 << 65 > 1 << 64)"] ["True"]
#guard prints ["var xs = [Int8(1), 2, 300]", "print(xs, xs[2] * 3)"] ["[1, 2, 44] -124"]

-- A power's exponent keeps its own type, and a literal base is an `Int`.
#guard prints ["var n = UInt8(3)", "print(2 ** n * 100, n ** 5)"] ["800 243"]
#guard rejects ["var n = UInt8(3)", "print(2 ** n + n)"] (.typeMismatch .int (.num (.int .uint8)))

-- Two types never mix, whichever is on the left.
#guard rejects ["print(Int8(1) + Int16(1))"] (.typeMismatch i8 i16)
#guard rejects ["var x: Int = Int64(1)"] (.typeMismatch .int (.num (.int .int64)))

-- The precedence of the operators, from the loosest.
#guard prints ["print(1 | 2 ^ 3 & 4 << 1 + 1, -3 ** 2, 2 ** 3 ** 2, ~2 ** 2)"] ["3 -9 512 -5"]
#guard prints ["print(-7 // 2, -7 % 2, Int8(-7) / 2, +5)"] ["-4 1 -3 5"]

-- Each in-place operator, on a variable, an element and a field.
#guard prints ["var x = UInt8(200)", "x += 100", "x -= 50", "x *= 3", "x //= 2", "x %= 100",
  "x **= 2", "x &= 255", "x |= 1", "x ^= 3", "x <<= 1", "x >>= 1", "print(x)"] ["106"]
#guard prints ["var xs: List[Int8] = [100, 2]", "xs[0] += xs[0]", "xs[1] **= 3", "print(xs)"]
  ["[-56, 8]"]

-- Conversions, bounds and the default value.
#guard prints ["print(Int8(200), UInt64(-1), Int(Int8(-1)), Int8(True), Int8())"]
  ["-56 18446744073709551615 -1 1 0"]
#guard prints ["print(Int8.MAX, UInt.MIN, Int16.min, Byte.max)", "var x = Int8(1)", "print(x.MAX)"]
  ["127 0 -32768 255", "127"]
#guard rejects ["print(Int8(\"5\"))"] (.noMatchingInit i8)

-- The boolean scalar is not `Bool`.
#guard prints ["var b: Scalar[DType.bool] = True", "print(b, b & False, ~b, Bool(b))"]
  ["True False False True"]
#guard prints ["print(True & False, True ^ True, ~False)"] ["False False True"]
#guard rejects ["print(+True)"] (.missingMethod .bool "__pos__")

-- A negative exponent stops the run; what the run does not settle is
-- outside the subset only when it is evaluated.
#guard main ["var n = -1", "print(2)", "print(2 ** n)"] == some (.failed .negativePower ["2"])
private def stops (ls : List String) : Bool := (main ls).any (· matches .outside ..)
#guard stops ["var n = 8", "var x = Int8(1)", "print(x << Int8(n))"]
#guard stops ["var x = Int.MIN", "var y = -1", "print(x // y)"]
#guard prints ["var x = Int.MIN", "var y = -1", "if y > 0:", "    print(x // y)", "print(1)"] ["1"]
#guard prints ["print(Int8.MIN // -1, Int8.MIN % -1)"] ["-128 0"]

-- An `Int` is preferred for a literal, and two other widths are ambiguous.
private def overloads (a b call : String) : List String :=
  [s!"def f(x: {a}):", "    print(1)", s!"def f(x: {b}):", "    print(2)", "def main():", s!"    f({call})"]
#guard ran (overloads "Int8" "Int" "5") == some (.finished ["2"])
#guard ran (overloads "Int8" "Int" "Int8(5)") == some (.finished ["1"])
#guard (ran (overloads "Int8" "Int16" "5")).any (· matches .rejected ⟨_, .ambiguousCall ..⟩)

-- A struct of the program takes the name of a number type.
#guard ["Int8", "Byte"].all fun n => ran ["@fieldwise_init", s!"struct {n}:", "    var a: Bool", "def main():",
  s!"    var b: {n} = {n}(True)", "    print(b.a)"] == some (.finished ["True"])
#guard ["UInt8", "Byte"].all fun n => ran ["@fieldwise_init", s!"struct {n}(Copyable):", "    var a: Int",
  s!"def f(data: Span[{n}, _]) -> Int:", "    return data[0].a",
  s!"def g(p: Pointer[{n}, _]) -> Int:", "    return p[].a",
  "def main():", s!"    var xs = [{n}(7)]", "    print(f(xs), g(Pointer(to=xs[0])))"] == some (.finished ["7 7"])

-- `Byte` is `UInt8` as the element type of a view and as the target of a pointer.
#guard ran ["def f(data: Span[Byte, _]) -> Int:", "    return len(data)",
  "def g(p: Pointer[Byte, _]) -> Byte:", "    return p[]",
  "def main():", "    var xs: List[UInt8] = [4, 5]", "    print(f(xs), g(Pointer(to=xs[1])))"] == some (.finished ["2 5"])

-- A struct's method for each new operator, reflected and in place.
#guard ran ["@fieldwise_init", "struct S(ImplicitlyCopyable):", "    var n: Int",
  "    def __and__(self, o: Int) -> Int:", "        return self.n & o",
  "    def __rtruediv__(self, o: Int) -> Int:", "        return o // self.n",
  "    def __ilshift__(mut self, o: Int):", "        self.n = self.n << o",
  "    def __pos__(self) -> Int:", "        return self.n",
  "def main():", "    var s = S(6)", "    s <<= 2", "    print(s & 8, 100 / s, +s)"] ==
  some (.finished ["8 4 24"])

-- An in-place method takes a receiver that may change, for every operator.
#guard (ran ["@fieldwise_init", "struct S(Copyable):", "    var n: Int",
  "    def __iand__(mut self, o: Int):", "        self.n = self.n & o",
  "def f(s: S):", "    s &= 1", "def main():", "    f(S(3))"]).any
  (· matches .rejected ⟨"f", .immutablePlace _⟩)

end MojoGrimoireTest.Parse.NumberTypes
