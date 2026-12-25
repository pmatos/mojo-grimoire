import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the overloads outside the subset (#408): two functions, or two
methods of one struct, of one name that the compiler takes as overloads end
with exit 3, at the line of the `def` that repeats the name, by the ruling of
2026-11-30 on #197. Two that it rejects as a redefinition keep the checker's
`duplicate`, and so do two of which one the compiler rejects alone. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.Overloads

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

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

/-- The functions `f` with the parameters `a`, on lines 1 and 2, and `b`,
on lines 3 and 4, both returning `Int`, then `main`, on lines 5 and 6. -/
private def twoFuns (a b : String) : List String :=
  [s!"def f({a}) -> Int:", "    return 1", s!"def f({b}) -> Int:", "    return 2",
   "def main():", "    print(1)"]

/-- The struct `S`, on lines 1 to 4, with the methods `m` of the
parameters `a`, on lines 5 and 6, and `b`, on lines 7 and 8, then `main`.
-/
private def twoMethods (a b : String) : List String :=
  ["struct S:", "    var v: Int", "    def __init__(out self):", "        self.v = 0",
   s!"    def m({a}) -> Int:", "        return 1", s!"    def m({b}) -> Int:",
   "        return 2", "def main():", "    print(1)"]

/-- Whether the program whose lines are `ls` is read, neither a syntax
error nor outside the subset, so that the checker decides it. -/
private def inSubset (ls : List String) : Bool := readLines ls matches .ok _

-- Several functions of the program may have the name of one of the library, which
-- they hide (#417). A loop over a list does not call the program's `len`.
#guard ["len", "print", "range"].all fun f =>
  inSubset [s!"def {f}(x: Bool) -> Int:", "    return 1", s!"def {f}(x: Int) -> Int:", "    return 2",
    "def main():", s!"    _ = {f}(3)"]
#guard runLines ["def len(x: Bool) -> Int:", "    return 1", "def len(x: Int) -> Int:", "    return 2",
    "def main():", "    var xs: List[Int] = [5]", "    for x in xs:", "        print(len(True), len(x), xs.__len__())"] ==
  some (.finished ["1 2 1"])

private def overloadedM : String := outsideOverload (some "S") "m"

private def dupF : Option Outcome := some (.rejected ⟨"", .duplicate "f"⟩)

private def dupM : Option Outcome := some (.rejected ⟨"S", .duplicate "m"⟩)

private def dupInit : Option Outcome := some (.rejected ⟨"S", .duplicate "__init__"⟩)

private def dupDeinit : Option Outcome := some (.rejected ⟨"S", .duplicate "__deinit__"⟩)

/-- The struct `S`, on lines 1 to 4, with two initializers of the
parameters `a`, on lines 5 and 6, and `b`, on lines 7 and 8, then `main`.
-/
private def twoInits (a b : String) : List String :=
  ["struct S:", "    var v: Int", s!"    def __init__({a}):", "        pass",
   s!"    def __init__({b}):", "        pass", "def main():", "    print(1)"]

/-- The struct `S`, on lines 1 to 4, with two destructors of the
parameters `a`, on lines 5 and 6, and `b`, on lines 7 and 8, then `main`,
named `n`, `__deinit__` or `__del__`.
-/
private def twoDestructors (n : String) (a b : String) : List String :=
  ["struct S:", "    var v: Int", "    def __init__(out self):", "        self.v = 0",
   s!"    def {n}({a}):", "        pass", s!"    def {n}({b}):", "        pass",
   "def main():", "    print(1)"]

-- Overloads that the compiler takes: other types, another number of
-- parameters, or another kind of convention, `var` or `ref` beside `imm`
-- or `mut`.
#guard inSubset (twoFuns "k: Int" "k: Bool")
#guard inSubset (twoFuns "k: Int" "k: Int, j: Int")
#guard inSubset (twoFuns "" "k: Int")
#guard inSubset (twoFuns "x: Int, y: Bool" "x: Bool, y: Int")
#guard inSubset (twoFuns "k: List[Int]" "k: List[Bool]")
#guard inSubset (twoFuns "k: Array[Int, 2]" "k: Array[Int, 3]")
#guard inSubset (twoFuns "var x: Int" "x: Int")
#guard inSubset (twoFuns "var x: Int" "mut x: Int")
#guard inSubset (twoFuns "ref x: Int" "x: Int")
#guard inSubset (twoFuns "var x: Int, y: Int" "x: Int, var y: Int")
#guard inSubset (twoMethods "self, k: Int" "self, k: Bool")
#guard inSubset (twoMethods "self" "self, k: Int")
#guard inSubset (twoMethods "self" "var self")
#guard inSubset (twoMethods "mut self" "var self")
#guard inSubset (twoMethods "self" "deinit self")
#guard inSubset (twoMethods "self, deinit k: S" "self, ref k: S")
-- A struct may have several initializers (#1753).
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def __init__(out self, k: Int):", "        self.v = k",
  "def main():", "    var s = S(4)", "    print(s.v)", "    print(S().v)"] == some (.finished ["4", "0"])
#guard inSubset (twoInits "out self" "out self, k: Int")
#guard inSubset (twoInits "out self, a: Int" "out self, b: Bool")
-- A second initializer or destructor of one signature is a redefinition,
-- which `duplicate` reports at the struct's declaration: whatever the
-- parameter names, with `imm` and `mut` one kind, and `__del__` the older
-- name of `__deinit__`.
#guard runLines (twoInits "out self" "out self") == dupInit
#guard runLines (twoInits "out self, a: Int" "out self, b: Int") == dupInit
#guard runLines (twoInits "out self, a: Int" "out self, mut b: Int") == dupInit
#guard runLines (twoDestructors "__deinit__" "deinit self" "deinit self") == dupDeinit
#guard runLines (twoDestructors "__deinit__" "deinit self" "deinit me: S") == dupDeinit
#guard runLines (twoDestructors "__del__" "deinit self" "deinit self") == dupDeinit
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def __deinit__(deinit self):", "        pass",
  "    def __del__(deinit self):", "        pass", "def main():",
  "    print(1)"] == dupDeinit
-- The special methods may have overloads too (#2047).
#guard inSubset ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def __getitem__(self, k: Int) -> Int:", "        return k",
  "    def __getitem__(self, k: Bool) -> Int:", "        return 7",
  "def main():", "    print(1)"]
-- The overload is reported at the second `def`, wherever the functions
-- stand, and before the constructs of the later bodies.
#guard inSubset ["def f(k: Int) -> Int:", "    return k", "def main():", "    print(f(3))",
  "def f(k: Bool) -> Int:", "    return 7"]
#guard outside ["def f(k: Int) -> Int:", "    return k", "def f(k: Bool) -> Int:",
  "    return y", "def main():", "    var s = String(1).resize(2)"] 6 (outsideStringMember "resize")
#guard outside ["def main():", "    var s = String(1).resize(2)", "def f(k: Int) -> Int:", "    return k",
  "def f(k: Bool) -> Int:", "    return 7"] 2 (outsideStringMember "resize")
-- A program outside the subset by an overload is so whatever other error
-- it has, a redefinition of another name included.
#guard runLines ["def f(k: Int) -> Int:", "    return 1", "def f(k: Bool) -> Int:",
  "    return 2", "def g() -> Int:", "    return 1", "def g() -> Int:", "    return 2",
  "def main():", "    print(1)"] == some (.rejected ⟨"", .duplicate "g"⟩)

-- Redefinitions that the compiler rejects keep `duplicate`: one signature,
-- whatever the names of the parameters and the results, with `imm` and
-- `mut` one kind, and `var` and `deinit` another.
#guard runLines (twoFuns "k: Int" "k: Int") == dupF
#guard runLines (twoFuns "a: Int" "b: Int") == dupF
#guard runLines (twoFuns "x: Int" "imm x: Int") == dupF
#guard runLines (twoFuns "x: Int" "mut x: Int") == dupF
#guard runLines (twoFuns "mut x: Int" "mut y: Int") == dupF
#guard runLines (twoFuns "var x: Int" "var y: Int") == dupF
#guard runLines (twoFuns "ref x: Int" "ref y: Int") == dupF
#guard runLines (twoFuns "x: List[Int]" "mut x: List[Int]") == dupF
#guard runLines ["def f(k: Int) -> Int:", "    return 1", "def f(k: Int) -> Bool:",
  "    return True", "def main():", "    print(1)"] == dupF
#guard runLines ["def f(k: Int):", "    pass", "def f(k: Int) -> Int:", "    return 1",
  "def main():", "    print(1)"] == dupF
#guard runLines (twoMethods "self, k: Int" "self, k: Int") == dupM
#guard runLines (twoMethods "self" "mut self") == dupM
#guard runLines (twoMethods "var self" "deinit self") == dupM
#guard runLines (twoMethods "self, var k: S" "self, deinit k: S") == dupM
-- `Self` is the struct.
#guard runLines (twoMethods "self, o: Self" "self, o: S") == dupM
-- One redefinition among three declarations rejects them all.
#guard runLines ["def f(k: Int) -> Int:", "    return 1", "def f(k: Bool) -> Int:",
  "    return 2", "def f(k: Int) -> Int:", "    return 3", "def main():", "    print(1)"] ==
  dupF
-- A free `main` takes no overloads, nor a name that is also a struct's or a
-- field's of the method's struct: the compiler rejects them, a second `main`
-- with a parameter with its shape (#852).
#guard runLines ["def main():", "    print(1)", "def main(x: Int):", "    print(x)"] ==
  some (.rejected ⟨"main", .noMain⟩)
#guard runLines ["struct S:", "    var m: Int", "    def __init__(out self):",
  "        self.m = 0", "    def m(self, a: Int) -> Int:", "        return a",
  "    def m(self, b: Bool) -> Int:", "        return 1", "def main():", "    print(1)"] ==
  dupM
#guard runLines ["struct f:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "def f(k: Int) -> Int:", "    return k", "def f(k: Bool) -> Int:",
  "    return 1", "def main():", "    print(1)"] == dupF
-- A method of a struct declared twice, a destructor, two `out` parameters,
-- and a free function's `deinit` parameter, which the compiler rejects for
-- themselves, keep the checker's error.
#guard runLines ["struct S:", "    var v: Int", "    def m(self, a: Int) -> Int:",
  "        return 1", "struct S:", "    var v: Int", "    def m(self, a: Bool) -> Int:",
  "        return 2", "def main():", "    print(1)"] ==
  some (.rejected ⟨"", .duplicate "S"⟩)
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def __deinit__(deinit self):", "        print(1)",
  "    def __deinit__(var self):", "        print(2)", "def main():",
  "    print(1)"] == some (.rejected ⟨"S", .duplicate "__deinit__"⟩)
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def __del__(deinit self):", "        print(1)",
  "    def __del__(var self):", "        print(2)", "def main():",
  "    print(1)"] == some (.rejected ⟨"S", .duplicate "__deinit__"⟩)
#guard (readLines ["struct S:", "    var v: Int", "    def __init__(out self, k: Int):",
  "        self.v = k", "    def __init__(out self, out r: Int):", "        self.v = 0",
  "        r = 1", "def main():", "    print(1)"]) matches .error (.syntax ⟨5, "function may not have multiple 'out' arguments"⟩)
-- The later `f`'s signature is resolved where the first `f` stands, before
-- the redefinition, so its `deinit` parameter is its error (#852).
#guard runLines (twoFuns "x: Int" "deinit x: Int") == some (.rejected ⟨"f", .invalidConvention "f"⟩)
#guard runLines (twoMethods "self, k: Int" "out self, k: Int") == none
-- Any other declaration that the compiler rejects alone keeps the
-- checker's error too: a parameter name repeated, a type that is not one
-- of the program, an `out` parameter with a result, a `deinit` parameter
-- not of the struct's type, a method without its `self`, an `__init__`
-- without `out self`, an origin of no parameter, an operator of the wrong
-- number of operands.
#guard inSubset (twoFuns "a: Int, a: Int" "a: Bool")
#guard inSubset (twoMethods "self, a: Int, a: Int" "self")
#guard inSubset (twoMethods "self, self: Int" "self, k: Int")
#guard inSubset (twoFuns "a: Self" "a: Int")
#guard inSubset (twoFuns "a: List[None]" "a: Int")
#guard inSubset (twoFuns "a: Foo" "a: Bar")
#guard inSubset (twoFuns "a: main" "a: Int")
#guard (readLines ["def f(x: Int, out r: Int) -> Int:", "    r = x", "    return x",
  "def f(x: Bool) -> Int:", "    return 1", "def main():", "    print(1)"]) matches .error (.syntax ⟨1, "functions must not declare both an 'out' argument and a return type"⟩)
#guard inSubset ["def f(ref x: Int) -> ref [y] Int:", "    return x", "def f(x: Bool) -> Int:",
  "    return 1", "def main():", "    print(1)"]
#guard inSubset (twoMethods "self, deinit k: Int" "self")
#guard inSubset (twoMethods "k: Int" "k: Bool")
#guard inSubset (twoMethods "k: Int, self" "self")
#guard inSubset (twoMethods "self: Int" "self, k: Int")
#guard inSubset ["struct S:", "    var v: Int", "    def __init__(out self, k: Int):",
  "        self.v = k", "    def __init__(mut self, k: Bool):", "        self.v = 1",
  "def main():", "    print(1)"]
#guard inSubset ["struct S:", "    var v: Int", "    def __init__(out self, k: Int):",
  "        self.v = k", "    def __init__(k: Int, j: Int):", "        pass",
  "def main():", "    print(1)"]
#guard inSubset ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def __add__(self, o: Self) -> Int:", "        return 1",
  "    def __add__(self) -> Int:", "        return 2", "def main():", "    print(1)"]
-- The `deinit` parameter of the struct's type, and `Self` in a method, are
-- taken.
#guard inSubset (twoMethods "self, deinit k: Self" "self, k: Self")
#guard inSubset (twoMethods "self, k: List[Self]" "self, k: Int")
-- An `out` parameter is no parameter of the signature: other parameters
-- tell overloads apart, and where they match, the results do: a result of
-- a struct's type from an `out` parameter differs from one from `-> S`,
-- or from an `out` parameter of another name; any other two are a
-- redefinition.
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "def f(x: Int):", "    pass", "def f(out x: Int):", "    x = 1",
  "def main():", "    print(f())"] == some (.finished ["1"])
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "def f() -> S:", "    return S()", "def f(out r: S):",
  "    r = S()", "def main():", "    print(1)"] == some (.finished ["1"])
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "def f(out r: S):", "    r = S()", "def f(out q: S):",
  "    q = S()", "def main():", "    print(1)"] == some (.finished ["1"])
#guard runLines ["def f(out r: Int):", "    r = 1", "def f(out q: Int):", "    q = 2",
  "def main():", "    print(1)"] == dupF
#guard runLines ["def f(x: Int) -> Int:", "    return 1", "def f(x: Int, out r: Int):",
  "    r = 2", "def main():", "    print(1)"] == dupF
#guard runLines ["def f():", "    pass", "def f(out r: Int):", "    r = 1",
  "def main():", "    print(1)"] == dupF
-- A call that fits two of them equally well is ambiguous (#761).
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "def f() -> S:", "    return S()", "def f(out r: S):",
  "    r = S()", "def main():", "    var s = f()"] ==
  some (.rejected ⟨"main", .ambiguousCall "f"⟩)

-- A method and a free function of one name are no overloads.
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def f(self) -> Int:", "        return 1", "def f() -> Int:",
  "    return 2", "def main():", "    var s = S()", "    print(s.f(), f())"] ==
  some (.finished ["1 2"])

/-- What `f(4)` runs where one of two functions that fit equally well may raise,
both with the result `e` of the type `t` (#1917). -/
private def raisingRuns (t e : String) : Option Outcome :=
  runLines [s!"def f(n: Int) raises -> {t}:", "    print(1)", s!"    return {e}",
    s!"def f(k: Int, *, z: Bool = False) -> {t}:", "    print(2)", s!"    return {e}",
    "def main() raises:", "    _ = f(4)"]

-- `raises` counts only where the result is returned in registers.
#guard raisingRuns "Int" "3" == some (.finished ["2"])
#guard raisingRuns "Optional[Int]" "3" == some (.finished ["2"])
#guard raisingRuns "String" "\"a\"" matches some (.rejected ⟨_, .ambiguousCall ..⟩)
#guard raisingRuns "List[Int]" "[3]" matches some (.rejected ⟨_, .ambiguousCall ..⟩)

end MojoGrimoireTest.Parse.Overloads
