import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of the decorator `@implicit` and of structs with several initializers
(#1753): where a value is converted, by which initializer, when, and the
errors. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/implicit/` records it.
-/

namespace MojoGrimoireTest.Parse.Implicit

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `C` converts from `Int` and `D`, and
prints each conversion and its death; `S2` converts from `C`; the setters of
`K` and `KC` take a `C`, and their getters give an `Int` and a `C`. -/
private def pre : List String :=
  ["struct D(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __deinit__(deinit self):", "        print(\"ddel\", self.n)",
   "struct C(ImplicitlyCopyable):", "    var n: Int",
   "    @implicit", "    def __init__(out self, n: Int):", "        print(\"conv\", n)", "        self.n = n",
   "    @implicit", "    def __init__(out self, d: D):", "        print(\"convd\", d.n)", "        self.n = d.n",
   "    def __init__(out self, a: Int, b: Int):", "        print(\"two\", a, b)", "        self.n = a + b",
   "    def __deinit__(deinit self):", "        print(\"cdel\", self.n)",
   "struct S2(ImplicitlyCopyable):", "    var c: C",
   "    @implicit", "    def __init__(out self, c: C):", "        self.c = c",
   "struct K:", "    def __init__(out self):", "        pass",
   "    def __getitem__(self, i: C) -> Int:", "        return i.n",
   "    def __setitem__(self, i: C, v: C):", "        print(\"set\", i.n, v.n)",
   "struct KC:", "    def __init__(out self):", "        pass",
   "    def __getitem__(self, i: C) -> C:", "        return i",
   "    def __setitem__(self, i: C, v: C):", "        print(\"set\", i.n, v.n)",
   "def rc(a: C):", "    print(\"rc\", a.n)",
   "def mc(mut a: C):", "    print(\"mc\", a.n)",
   "def rcc(a: C, b: C):", "    print(\"rcc\", a.n, b.n)",
   "def ov(c: C):", "    print(\"ov C\")", "def ov(n: Int):", "    print(\"ov Int\")",
   "def oo(c: C):", "    print(\"oo C\")", "def oo(n: Float64):", "    print(\"oo F\")",
   "def e(n: Int) -> Int:", "    print(\"e\", n)", "    return n",
   "def give(n: Int) -> C:", "    return n"]

/-- The source of the declarations `ds` and a `main` whose body is `body`. -/
private def source (ds body : List String) : String :=
  "\n".intercalate (ds ++ "def main():" :: body.map ("    " ++ ·)) ++ "\n"

/-- Parses and runs the program of `body` after `pre`; a syntax error gives
`none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse (source pre body) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body` after
`pre`. -/
private def rejection (body : List String) : Option CheckError :=
  match parse (source pre body) with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

/-- Whether `@implicit` stands where it may not in the declarations `ds`. -/
private def misapplied (ds : List String) : Bool :=
  match parse (source ds ["pass"]) with
  | .ok prog => match checkProgram prog with
    | .error r => (r.error matches .invalidDecorator ..)
    | .ok _ => false
  | .error _ => false

-- A variable with a type, an assignment, a `return`, an argument and an
-- element expect a type.
#guard runMain ["var c: C = 1", "print(\"s\", c.n)"] == some (.finished ["conv 1", "s 1", "cdel 1"])
#guard runMain ["var c = C(1)", "print(\"a\", c.n)", "c = 2", "print(\"s\", c.n)"] ==
  some (.finished ["conv 1", "a 1", "cdel 1", "conv 2", "s 2", "cdel 2"])
#guard runMain ["var c = give(4)", "print(\"s\", c.n)"] == some (.finished ["conv 4", "s 4", "cdel 4"])
#guard runMain ["rc(1)"] == some (.finished ["conv 1", "rc 1", "cdel 1"])

-- The value that is converted dies at its last use, which may be this one.
#guard runMain ["var d = D(4)", "rc(d)", "print(\"s\")"] ==
  some (.finished ["convd 4", "ddel 4", "rc 4", "cdel 4", "s"])
#guard runMain ["var d = D(4)", "rc(d)", "print(\"s\", d.n)"] ==
  some (.finished ["convd 4", "rc 4", "cdel 4", "s 4", "ddel 4"])

-- The arguments are all evaluated before the first conversion.
#guard runMain ["rcc(e(1), e(2))"] ==
  some (.finished ["e 1", "e 2", "conv 1", "conv 2", "rcc 1 2", "cdel 2", "cdel 1"])

-- A store through a setter first gives the value the type of the getter's
-- result, and then converts the arguments of the setter.
#guard runMain ["var k = K()", "k[e(3)] = e(4)"] ==
  some (.finished ["e 3", "e 4", "conv 3", "conv 4", "set 3 4", "cdel 4", "cdel 3"])
#guard (rejection ["var k = K()", "k[C(3)] = C(4)"]) matches some (.typeMismatch ..)
#guard runMain ["var k = KC()", "k[e(3)] = e(4)"] ==
  some (.finished ["e 3", "e 4", "conv 4", "conv 3", "set 3 4", "cdel 3", "cdel 4"])

-- The type matches exactly, and one conversion never follows another.
#guard (rejection ["var c: C = True", "print(c.n)"]) matches some (.typeMismatch ..)
#guard (rejection ["var c: C = 1.5", "print(c.n)"]) matches some (.typeMismatch ..)
#guard (rejection ["var s: S2 = 1", "print(s.c.n)"]) matches some (.typeMismatch ..)
#guard (rejection ["var o: Optional[C] = 1"]) matches some (.typeMismatch ..)

-- A `mut` parameter takes no converted value.
#guard (rejection ["mc(1)"]) matches some (.immutablePlace ..)
#guard (rejection ["var n = 1", "mc(n)"]) matches some (.typeMismatch ..)

-- A construction chooses among all the initializers, and a call prefers the
-- declaration that needs no conversion.
#guard runMain ["var c = C(1, 2)", "print(\"s\", c.n)"] == some (.finished ["two 1 2", "s 3", "cdel 3"])
#guard (rejection ["var c = C(True)", "print(c.n)"]) matches some (.noMatchingInit ..)
#guard runMain ["ov(1)"] == some (.finished ["ov Int"])
#guard (rejection ["oo(1)"]) matches some (.ambiguousCall ..)

-- Each initializer is read as the last one is, also one that hides a name of
-- an outer block or that writes `Self`.
#guard (match parse (source ["struct A(ImplicitlyCopyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        var k = n", "        if n > 1:",
    "            var k = 10", "            print(k)", "        self.n = k",
    "    def __init__(out self, o: Self, m: Int):", "        self.n = o.n + m",
    "    def __init__(out self, a: Int, b: Int):", "        self.n = a"]
    ["var a = A(3)", "var b = A(a, 4)", "print(a.n, b.n)"]) with
  | .ok prog => run prog 100000 == .finished ["10", "3 7"]
  | .error _ => false)

-- The decorator stands before an `__init__` that takes one positional
-- argument.
#guard misapplied ["struct S:", "    @implicit", "    def m(self):", "        pass"]
#guard misapplied ["struct S:", "    @implicit", "    def __init__(out self):", "        pass"]
#guard misapplied ["struct S:", "    @implicit", "    def __init__(out self, a: Int, b: Int):", "        pass"]
#guard !misapplied ["struct S:", "    @implicit", "    def __init__(out self, a: Int, b: Int = 2):", "        pass"]
#guard misapplied ["struct S:", "    @implicit", "    def __init__(out self, a: Int, *, b: Int):", "        pass"]
#guard misapplied ["struct S:", "    @implicit", "    def __init__(out self, var **k: Int):", "        pass"]
#guard !misapplied ["struct S:", "    @implicit", "    def __init__(out self, *a: Int):", "        pass"]

/-- What the program runs whose struct `Q` has an initializer with the line `a` before it and
the parameters `ps`, and one with the line `b` and the parameters `qs`. -/
private def choice (a ps b qs : String) (body : List String) : Option Outcome :=
  match parse (source (["struct Q(Copyable):", "    var t: Int"] ++ (if a.isEmpty then [] else ["    " ++ a]) ++
      [s!"    def __init__(out self, {ps}):", "        self.t = 1"] ++ (if b.isEmpty then [] else ["    " ++ b]) ++
      [s!"    def __init__(out self, {qs}):", "        self.t = 2",
       "def f(q: Q):", "    print(q.t)", "def text() -> String:", "    return \"a\""]) body) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def ambiguous : Option Outcome → Bool
  | some (.rejected ⟨_, .ambiguousCall ..⟩) => true
  | _ => false

-- Of two initializers that fit a call equally well, the one without
-- `@implicit` runs; a parameter in brackets decides before that (#1917).
#guard choice "@implicit" "n: Int" "" "k: Int, *, z: Bool = False" ["print(Q(4).t)"] == some (.finished ["2"])
#guard choice "" "n: Int" "@implicit" "k: Int, *, z: Bool = False" ["print(Q(4).t)"] == some (.finished ["1"])
#guard ambiguous (choice "@implicit" "n: Int" "@implicit" "k: Int, *, z: Bool = False" ["print(Q(4).t)"])
#guard choice "@implicit" "n: Int" "" "k: Int, *, z: Bool = False" ["var q: Q = 4", "print(q.t)"] == some (.finished ["1"])

-- A conversion chooses among the `@implicit` ones as a call does: a variable
-- goes to the read parameter, a new value to the `var` one.
#guard choice "@implicit" "n: String" "@implicit" "var k: String" ["var s = text()", "var q: Q = s", "print(q.t)"]
  == some (.finished ["1"])
#guard choice "@implicit" "n: String" "@implicit" "var k: String" ["var q: Q = text()", "print(q.t)"]
  == some (.finished ["2"])
#guard ambiguous (choice "@implicit" "n: Int" "@implicit" "k: Int, *, z: Bool = False" ["var q: Q = 4", "print(q.t)"])
#guard (choice "@implicit" "n: Int" "@implicit" "k: Int, *, z: Bool = False" ["f(4)"])
  matches some (.rejected ⟨_, .typeMismatch ..⟩)

end MojoGrimoireTest.Parse.Implicit
