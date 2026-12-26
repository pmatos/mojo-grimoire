import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run

/-!
Tests of the class of an error in the rarer places a name can stand in (#1596):
the origin of a reference, the operands of `**`, `Self` as a value, a free
function with the name of an operator, arguments in brackets, the traits of a
struct and results named `out`. Each expected class is the compiler's (the
pinned nightly), recorded for the same programs in `tests/sweep/error-places`.
-/

namespace MojoGrimoireTest.Check.ErrorPlaces

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Driver

/-- The class of the error of the program of the lines `ls`: none when it is
valid, and an empty one when it is outside the subset. -/
private def errorClass (ls : List String) : Option String :=
  match readProgram ("\n".intercalate ls ++ "\n") with
  | .error (.rejected r) => some (CheckError.className r.error)
  | .error _ => some ""
  | .ok prog => match checkProgram prog with
    | .error r => some (CheckError.className r.error)
    | .ok _ => none

/-- Whether the declarations `ls`, before an empty `main`, have an error of the class `c`. -/
private def declares (ls : List String) (c : String) : Bool :=
  errorClass (ls ++ ["def main():", "    pass"]) == some c

/-- Whether the statements `ls` of `main`, after the declarations `before`, have an
error of the class `c`. -/
private def rejects (ls : List String) (c : String) (before : List String := []) : Bool :=
  errorClass (before ++ "def main():" :: ls.map ("    " ++ ·)) == some c

/-- Whether the statements `ls` of `main` have no error. -/
private def accepts (ls : List String) : Bool :=
  errorClass ("def main():" :: ls.map ("    " ++ ·)) == none

/-- The function whose result refers to the origin `o`. -/
private def refers (o : String) : List String := [s!"def sr(xs: List[Int]) -> ref[{o}] Int:", "    return xs[0]"]

/-- The function whose parameter `xs` has the origin `o`. -/
private def takes (o : String) : List String := [s!"def sr(ref[{o}] xs: List[Int], ys: List[Int]):", "    pass"]

/-- The struct `S` with a field `x`, a method `g`, and the lines `ls` as a method's body. -/
private def inside (ls : List String) : List String :=
  ["struct S:", "    var x: Int", "    def g(self):", "        pass", "    def f(self):"] ++ ls.map ("        " ++ ·)

-- A name in an origin: of nothing, overloaded, or of what has no place.
#guard declares (refers "b") "unknownVariable"
#guard declares (refers "xs, b") "unknownVariable"
#guard declares (refers "len") "ambiguousCall"
#guard declares (refers "print") "escapingReference"
#guard declares (refers "Int") "escapingReference"
#guard declares (refers "Copyable") "escapingReference"
#guard declares (refers "True") "escapingReference"
#guard declares ("comptime N = 3" :: refers "N") "escapingReference"
#guard declares ["def a[n: Int](xs: List[Int]) -> ref[n] Int:", "    return xs[0]"] "escapingReference"
#guard declares ["struct S:", "    var x: Int", "    def f(self) -> ref[x] Int:", "        return self.x"] "unknownVariable"

-- The origin of a parameter knows those before it, and comes before the type of the next.
#guard declares (takes "ys") "unknownVariable"
#guard declares (takes "len") "ambiguousCall"
#guard declares ("comptime N = 3" :: takes "N") "escapingReference"

-- `**` has several overloads, and any other operator of a number one.
#guard rejects ["var x = 2", "var xs = [1]", "print(x ** xs)"] "noMatchingMethod"
#guard rejects ["var x = 2.0", "print(x ** String(\"a\"))"] "noMatchingMethod"
#guard rejects ["var x = 2", "var xs = [1]", "print(x * xs)"] "typeMismatch"
#guard accepts ["var x = 2.0", "print(x ** 2)"]

-- `Self` as a value has the errors of the struct's name.
#guard declares (inside ["print(Self)"]) "notPrintable"
#guard declares (inside ["Self = 1"]) "immutablePlace"
#guard declares (inside ["var t = Self + 1"]) "missingMethod"
#guard declares (inside ["print(Self.zz)"]) "unknownAttribute"
#guard declares (inside ["print(Self.x)"]) "unknownVariable"

-- A free function is checked as the operator in place that its name is.
#guard declares ["def __iadd__(mut a: Int, b: Int) -> Int:", "    return b"] "invalidReturn"
#guard declares ["def __iadd__(mut a: Int):", "    pass"] "arityMismatch"
#guard declares ["def __add__(a: Int, b: Int):", "    pass"] "notAMethod"

-- `__new__` is no method.
#guard declares ["struct S:", "    var x: Int", "    def __new__(self):", "        pass"] "invalidType"
#guard declares ["struct S:", "    var x: Int", "    @staticmethod", "    def __new__(a: Int):", "        pass"] "invalidSelf"

-- A member of a type where a type is written.
#guard declares ("def h(x: S.zz):" :: "    pass" :: inside ["pass"]) "unknownAttribute"
#guard declares ("def h(x: S.x):" :: "    pass" :: inside ["pass"]) "unknownVariable"
#guard declares ("def h(x: S.g):" :: "    pass" :: inside ["pass"]) "valueAsType"

-- A value as an argument that must be a type; a name of nothing in it comes first.
#guard rejects ["var x: List[N] = []"] "typeMismatch" ["comptime N = 3"]
#guard rejects ["var x: List[N] = []"] "typeMismatch" ["comptime N = Copyable"]
#guard rejects ["var x: List[1 + 2] = []"] "typeMismatch"
#guard rejects ["var x: List[N + nosuch] = []"] "unknownVariable" ["comptime N = 3"]

-- A member of a generic type whose arguments are not given.
#guard rejects ["print(Dict.K)"] "arityMismatch"
#guard rejects ["print(Dict.x)"] "unknownAttribute"

-- The list of traits of a struct.
#guard declares ["struct S(S):", "    var x: Int"] "recursiveStruct"
#guard declares ["struct A(B):", "    var x: Int", "struct B(A):", "    var x: Int"] "recursiveStruct"
#guard declares ["struct S(Dict):", "    var x: Int"] "invalidType"
#guard declares ["struct S(Int):", "    var x: Int"] "traitConformance"

-- A result named `out` that gets no value: read in registers, or left unset in memory.
#guard declares ["def pick(out r: Int):", "    pass"] "uninitializedUse"
#guard declares ["def pick(out r: StaticString):", "    pass"] "uninitializedUse"
#guard declares ["def pick(out r: List[Int]):", "    pass"] "uninitializedAtExit"
#guard declares ["def pick(out r: Int) raises:", "    pass"] "uninitializedAtExit"

-- An expression in an origin: a value, a place in parentheses, or a name of nothing.
#guard ["3", "-1", "1.5", "\"a\"", "None", "xs[0] + 1", "Int(3)", "List[Int]", "origin_of(3)", "xs, 3"].all fun o =>
  declares (refers o) "escapingReference"
#guard ["b(3)", "len(b)", "b, 3", "origin_of(b())"].all fun o => declares (refers o) "unknownVariable"
#guard errorClass (["def el(xs: List[Int], i: Int) -> ref[(xs)[i + 1]] Int:", "    return xs[0]", "def main():", "    pass"]) == none
#guard declares (takes "3") "escapingReference"

-- The exponent of an in-place power is an `Int`.
#guard accepts ["var x = 2.5", "x **= 2", "print(x)"]
#guard rejects ["var x = 2.5", "x **= 1.5"] "violatedConstraint"
#guard rejects ["var x = 2.5", "x **= x"] "typeMismatch"
#guard rejects ["var x = 2", "x **= UInt8(2)"] "typeMismatch"
#guard rejects ["var x = 2", "x **= \"a\""] "typeMismatch"
#guard rejects ["var x = 2", "x.__ipow__(UInt8(2))"] "typeMismatch"
#guard rejects ["var x = [2.5]", "x[0] **= x[0]"] "typeMismatch"

-- The index of a number is no other type, and is not copied first.
#guard rejects ["var k = 7", "var xs: List[Int] = [0]", "k[xs] = 1"] "typeMismatch"

-- No function is named `__new__`, and `__await__` takes one operand.
#guard declares ["def __new__(a: Int):", "    pass"] "invalidSelf"
#guard declares ["def __new__(a: b):", "    pass"] "unknownVariable"
#guard declares ["def __await__(a: Int, b: Int):", "    pass"] "arityMismatch"

/-- The struct `S` with the list of traits `ts`, after a generic struct and a function. -/
private def lists (ts : String) : List String :=
  ["struct G[T: Copyable]:", "    pass", "def g():", "    pass", s!"struct S({ts}):", "    var x: Int"]

-- A list of traits with a type, a value or a trait with arguments.
#guard ["List[Int]", "G[Int]", "Int", "Optional[Int]", "Copyable, List[Int]", "not List[Int]"].all fun t =>
  declares (lists t) "traitConformance"
#guard ["1", "\"a\"", "g()", "Copyable, 1", "(1, 2)"].all fun t => declares (lists t) "valueAsType"
#guard ["b[Int]", "List[b]", "b, 1", "b()"].all fun t => declares (lists t) "unknownVariable"
#guard declares (lists "G") "invalidType"
#guard declares (lists "Copyable[Int]") "notAList"

end MojoGrimoireTest.Check.ErrorPlaces
