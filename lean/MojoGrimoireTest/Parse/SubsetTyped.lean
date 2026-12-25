import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the constructs outside the subset that need the types of the
program (`MojoGrimoire.Parse.typedOutsideSubset`): a member of a list whose
types the model does not have yet (#911), a compile-time member of a
value (#977), and a call of a function that declares `raises` in a function
that does not (#938).
-/

namespace MojoGrimoireTest.Parse.SubsetTyped

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Whether the program whose lines are `ls` is read. -/
private def reads (ls : List String) : Bool :=
  readLines ls matches .ok _

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
private def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  match readLines ls with
  | .error e => e == .outside ⟨n, m⟩
  | .ok _ => false

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- `main`, on line 1, with a list `xs` on line 2, then `body`. -/
private def withList (body : List String) : List String :=
  ["def main():", "    var xs: List[Int] = [1, 2, 3]"] ++ body.map ("    " ++ ·)

/-- A compile-time member that the model has no value for is outside the subset
only on a value that has it (#977). Report the line of the enclosing statement. -/
private def compileMember (ls : List String) (n : Nat) (m : String) : Bool :=
  outside ls n s!"the compile-time member `{m}`"

/-- Whether the program whose lines are `ls` is rejected in `main` with `e`. -/
private def rejected (ls : List String) (e : CheckError) : Bool :=
  runLines ls == some (.rejected ⟨"main", e⟩)

-- What the type of a list or an array alone gives is a value, or a type that
-- nothing can print or change (#982). The value it is named on may be gone.
#guard ["T", "IteratorType", "IteratorOwnedType", "__unsafe_is_trivially_copyable",
    "__unsafe_is_trivially_movable", "__unsafe_is_trivially_deinitable"].all fun m =>
  runLines (withList [s!"_ = xs.{m}"]) == some (.finished []) &&
  runLines ["def main():", "    var a = [1, 2]", s!"    _ = a.{m}"] == some (.finished []) &&
  (runLines (withList [s!"xs.{m} = 1"]) matches some (.rejected ⟨_, .immutablePlace _⟩))
#guard runLines (withList ["print(xs.T)"]) matches some (.rejected ⟨_, .notPrintable _⟩)
#guard runLines (withList ["print(xs.__unsafe_is_trivially_copyable, xs.__unsafe_is_trivially_movable,",
    "    xs.__unsafe_is_trivially_deinitable)"]) == some (.finished ["False True False"])
#guard runLines ["def main():", "    var a = [1, 2]", "    print(a.__unsafe_is_trivially_copyable)"] ==
  some (.finished ["True"])
#guard runLines (withList ["ref y = xs[0]", "print(y.__unsafe_is_trivially_movable)"]) == some (.finished ["True"])
#guard outside (withList ["print(xs._storage)", "print(xs.T)"]) 3 (outsideListMember "_storage")

-- These names also denote compile-time values or types on scalars.
-- The bounds of a number are constants of its type (#1331).
#guard compileMember ["def main():", "    var x = 1", "    _ = x.ConversionToPythonErrorType"] 3
  "ConversionToPythonErrorType"
#guard compileMember ["def main():", "    var b = True", "    _ = b.ConversionToPythonErrorType"] 3
  "ConversionToPythonErrorType"
#guard runLines ["def main():", "    var b = False", "    print(b.MAX, b.MIN, Bool.max, Bool.min)"] ==
  some (.finished ["True False True False"])
#guard runLines ["def main():", "    var x = 1", "    print(Int(x.length))"] == some (.finished ["1"])
#guard ["DTYPE", "ParamListType",
    "device_type", "static_value", "is_static_value", "is_tuple", "is_value"].all fun m =>
  compileMember ["def main():", "    var x = 1", s!"    _ = x.{m}"] 3 m
#guard reads ["def main():", "    var b = True", "    _ = b.length"]
#guard reads ["def main():", "    var x = 1", "    _ = x.dtype"]
#guard reads (withList ["_ = xs.length"])

-- The flags belong to scalars and to structs too. The copy flag needs
-- a copyable struct, even when the flag's value would be false.
#guard ["__unsafe_is_trivially_movable", "__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable"].all fun m =>
  runLines ["def main():", "    var x = 1", "    var b = True", s!"    print(x.{m}, b.{m}, Int.{m})"] ==
    some (.finished ["True True True"])
#guard rejected ["@fieldwise_init", "struct S(Movable):", "    var x: Int", "def main():",
    "    var s = S(1)", "    print(s.__unsafe_is_trivially_movable, S.__unsafe_is_trivially_copyable)"]
  (.unknownAttribute "S" "__unsafe_is_trivially_copyable")

/-- The flag `m` of a copyable struct `S` with the members `body`. -/
private def flagOf (m : String) (body : List String) : Option Outcome :=
  runLines (["struct S(Copyable):"] ++ body.map ("    " ++ ·) ++ ["def main():", s!"    print(S.__unsafe_is_trivially_{m})"])

#guard ["copyable", "movable", "deinitable"].all (flagOf · ["var x: Int", "var b: Bool"] == some (.finished ["True"]))
-- A String is moved by its bytes alone, but its copy and its death do more.
#guard flagOf "copyable" ["var s: String"] == some (.finished ["False"])
#guard flagOf "movable" ["var s: String"] == some (.finished ["True"])
#guard flagOf "deinitable" ["var s: String"] == some (.finished ["False"])
#guard flagOf "deinitable" ["var x: Int", "def __deinit__(deinit self):", "    pass"] == some (.finished ["False"])
#guard reads ["def main():", "    var n = print(1)", "    _ = n.__unsafe_is_trivially_deinitable"]
#guard reads ["def main():", "    var x = 1", "    _ = x.T"]
#guard reads ["def main():", "    var x: Undeclared", "    _ = x.__unsafe_is_trivially_deinitable"]
#guard reads (withList ["_ = xs.IteratorTypes"])
#guard runLines ["@fieldwise_init", "struct S:", "    var T: Int", "    var length: Int",
  "    def IteratorType(self) -> Int:", "        return self.length",
  "def main():", "    var xs: List[Int] = [1]", "    if True:", "        var xs = S(2, 3)",
  "        print(xs.T, xs.length, xs.IteratorType())"] == some (.finished ["2 3 3"])

-- The members of a list whose types the model lacks, called or not, read
-- or assigned, also inside an argument or a nested list's element.
#guard reads (withList ["print(xs.index(2))"])
#guard outside (withList ["print(xs.unsafe_take_allocation(2))"]) 3 (outsideListMember "unsafe_take_allocation")
#guard reads (withList ["_ = xs.__iter__()", "_ = xs.__reversed__()"])
-- A method that is not called is no value, and nothing changes it (#935).
#guard runLines (withList ["print(xs.byte_length)"]) matches some (.rejected ⟨_, .typeMismatch _ _⟩)
#guard ["var f = xs.byte_length", "ref f = xs.byte_length", "_ = xs.byte_length", "xs.byte_length"].all fun l =>
  rejected (withList [l]) (.unsupportedBoundMethod "byte_length")
#guard ["xs.byte_length = 1", "xs.byte_length += 1", "xs.byte_length = zz"].all fun l =>
  runLines (withList [l]) matches some (.rejected ⟨_, .immutablePlace _⟩)
#guard rejected (withList ["_ = xs.pop"]) (.ambiguousCall "pop")
-- String elements occupy a known slot. An unknown type has no layout.
#guard reads ["def f(xs: List[String]):", "    print(xs.byte_length())", "def main():", "    pass"]
#guard outside ["def f(xs: List[Unknown]):", "    print(xs.byte_length())", "def main():", "    pass"] 2
  (outsideListMember "byte_length")
#guard reads (withList ["_ = xs.__init__()"])
#guard runLines (withList ["print(xs.__init__)"]) matches some (.rejected ⟨_, .typeMismatch _ _⟩)
#guard rejected (withList ["xs^.__deinit__"]) (.unsupportedBoundMethod "__deinit__")
#guard reads (withList ["var n = 0", "n.__init__(range(1))"])
#guard outside (withList ["print(xs._storage)"]) 3 (outsideListMember "_storage")
#guard outside (withList ["xs._storage = 2"]) 3 (outsideListMember "_storage")
#guard outside (withList ["print(len(xs), xs._dealloc_storage(10))"]) 3 (outsideListMember "_dealloc_storage")
#guard outside (withList ["var ys: List[List[Int]] = [[1]]", "print(ys[0]._storage)"]) 4
  (outsideListMember "_storage")
#guard outside (withList ["if xs.unsafe_take_allocation(1) == 0:", "    pass"]) 3
  (outsideListMember "unsafe_take_allocation")
#guard outside (withList ["var k = 0", "while k < 1:", "    k += xs.unsafe_take_allocation(1)"]) 5
  (outsideListMember "unsafe_take_allocation")
-- The first in the file wins, over a reversed range on a later line too.
#guard outside (withList ["print(xs._storage)", "var s = reversed(range(1))"]) 3
  (outsideListMember "_storage")
#guard outside (withList ["var s = String(1).resize(2)", "print(xs._storage)"]) 3 (outsideStringMember "resize")
-- In a function never called, and inside a struct's method.
#guard outside ["def f(xs: List[Int]) -> Int:", "    return xs.unsafe_take_allocation(1)",
  "def main():", "    pass"] 2 (outsideListMember "unsafe_take_allocation")
#guard outside ["struct S:", "    var xs: List[Int]", "    def __init__(out self):",
  "        self.xs = [1]", "    def n(self) -> Int:", "        return self.xs._storage",
  "def main():", "    pass"] 6 (outsideListMember "_storage")
-- A name that a list lacks, misspelt or of a method the model has, is read,
-- and validation reports it; so is a struct's own member of such a name.
#guard reads (withList ["print(xs.find(2))"])
#guard reads (withList ["print(xs._data)"])
#guard reads (withList ["xs.extend([4])"])
#guard reads ["struct S:", "    var _len: Int", "    def __init__(out self):",
  "        self._len = 3", "    def index(self) -> Int:", "        return self._len",
  "def main():", "    var s = S()", "    print(s._len, s.index())"]

/-- A raising function `boom` on lines 1 and 2, a struct `S` whose
initializer, `m` and `__add__` raise, on lines 3 to 10, then the
function `main` on line 11, raising when `raises` holds, whose body is
`body`, from line 12. -/
private def raising (raises : Bool) (body : List String) : List String :=
  ["def boom(x: Int) raises -> Int:", "    return x",
   "struct S:", "    var v: Int",
   "    def __init__(out self, v: Int) raises:", "        self.v = v",
   "    def m(self) raises -> Int:", "        return self.v",
   "    def __add__(self, o: S) raises -> S:", "        return S(self.v + o.v)",
   if raises then "def main() raises:" else "def main():"] ++ body.map ("    " ++ ·)

-- A call that may raise, in a function that does not: a free function's,
-- an initializer's, a method's and an operator's.
#guard runLines (raising false ["print(boom(1))"]) == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (raising false ["var s = S(1)"]) == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (raising false ["_ = boom(1)"]) == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (raising false ["var k = 0", "while boom(k) < 1:", "    k += 1"]) == some (.rejected ⟨"main", .raisingCall⟩)
-- Naming the function does not call it. Its type governs the later call.
#guard reads (raising false ["var g = boom"])
#guard runLines (raising false ["var g = boom", "print(g(1))"]) == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (raising true ["var g = boom", "print(g(1))"]) == some (.finished ["1"])
-- The same calls in a function that raises are in the subset, and run.
#guard runLines (raising true ["print(boom(1))"]) == some (.finished ["1"])
#guard runLines (raising true ["var s = S(4)", "var t = s + s", "print(s.m(), t.v)"]) ==
  some (.finished ["4 8"])
-- A raising function that is not called, a variable that hides it, and a
-- struct method of the same name as a raising free function.
#guard runLines (raising false ["print(2)"]) == some (.finished ["2"])
#guard runLines (raising false ["var boom = 3", "print(boom)"]) == some (.finished ["3"])
#guard runLines ["def m() raises -> Int:", "    return 1", "struct T:", "    var v: Int",
  "    def __init__(out self, v: Int):", "        self.v = v",
  "    def m(self) -> Int:", "        return self.v",
  "def main():", "    var t = T(3)", "    print(t.m())"] == some (.finished ["3"])
-- Of an overloaded name, only a call of the overload that raises counts,
-- the second declaration's as well as the first's.
private def overloads (raisingFirst : Bool) (arg : String) : List String :=
  [if raisingFirst then "def f(x: Int) raises -> Int:" else "def f(x: Int) -> Int:", "    return x",
   if raisingFirst then "def f(x: Bool) -> Int:" else "def f(x: Bool) raises -> Int:", "    return 7",
   "def main():", s!"    print(f({arg}))"]
#guard runLines (overloads true "True") == some (.finished ["7"])
#guard runLines (overloads true "1") == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (overloads false "1") == some (.finished ["1"])
#guard runLines (overloads false "True") == some (.rejected ⟨"main", .raisingCall⟩)

-- The supplied comparison is nonraising. Only the source overload raises.
private def raisingComparison (expr : String) : List String :=
  ["def inc(x: Int) -> Int:", "    return x + 1", "@fieldwise_init",
   "struct P(Equatable, Movable):", "    var x: Int",
   "    def __eq__(self, g: def(Int) thin -> Int) raises -> Bool:",
   "        return g(self.x) == 2", "def main():", "    var a = P(1)", s!"    print({expr})"]

#guard runLines (raisingComparison "a == inc") == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (raisingComparison "inc == a") == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (raisingComparison "a.__eq__(inc)") == some (.rejected ⟨"main", .raisingCall⟩)
#guard runLines (raisingComparison "a == a") == some (.finished ["True"])

end MojoGrimoireTest.Parse.SubsetTyped
