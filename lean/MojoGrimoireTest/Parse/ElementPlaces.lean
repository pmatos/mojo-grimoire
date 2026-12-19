import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the subscripts of a struct that declares `__getitem__` outside a
bare argument (#1582): under a field or an element of an assignment's
target, as a method's receiver, and as an argument of an overloaded call.
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/operand-order/` records it.
-/

namespace MojoGrimoireTest.Parse.ElementPlaces

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `E`'s methods print; `L` and `H` have getters that return references
and no setter; `U` and `S` have a getter and a setter; `VE` and `V` have a
getter alone; `g` and `h` are overloaded; `K` and `KC` print their numbers
when they die; `RS` has a getter that returns a reference, and a setter. -/
private def decls : List String :=
  ["@fieldwise_init", "struct E(Copyable, Movable):", "    var n: Int",
    "    def bump(mut self):", "        print(\"bump\", self.n)", "        self.n += 1",
    "    def show(self):", "        print(\"show\", self.n)", "struct L(Movable):",
    "    var xs: List[Int]", "    def __init__(out self):", "        self.xs = [1, 2]",
    "    def __getitem__(ref self, i: Int) -> ref[self] List[Int]:",
    "        print(\"lget\", i)", "        return self.xs", "struct H(Movable):", "    var e: E",
    "    def __init__(out self):", "        self.e = E(1)",
    "    def __getitem__(ref self, i: Int) -> ref[self] E:", "        print(\"hget\", i)",
    "        return self.e", "struct U(Movable):", "    var e: E", "    def __init__(out self):",
    "        self.e = E(1)", "    def __getitem__(self, i: Int) -> E:",
    "        print(\"uget\", i)", "        return self.e.copy()",
    "    def __setitem__(mut self, i: Int, v: E):", "        print(\"uset\", i, v.n)",
    "        self.e = v.copy()", "struct VE(Movable):", "    var e: E",
    "    def __init__(out self):", "        self.e = E(1)",
    "    def __getitem__(self, i: Int) -> E:", "        print(\"veget\", i)",
    "        return self.e.copy()", "struct V(Movable):", "    var a: Int",
    "    def __init__(out self):", "        self.a = 0",
    "    def __getitem__(self, i: Int) -> Int:", "        print(\"vget\", i)",
    "        return self.a", "struct S(Movable):", "    var a: Int",
    "    def __init__(out self):", "        self.a = 0",
    "    def __getitem__(self, i: Int) -> Int:", "        print(\"sget\", i)",
    "        return self.a", "    def __setitem__(mut self, i: Int, v: Int):",
    "        print(\"sset\", i, v)", "        self.a = v", "def p(x: Int) -> Int:",
    "    print(\"p\", x)", "    return x", "def g(mut x: String, y: Int):",
    "    print(\"gS\", x, y)", "def g(mut x: Int, y: String):", "    print(\"gI\", x, y)",
    "    x += 1", "def h(x: Int):", "    print(\"read\", x)", "def h(var x: Int):",
    "    print(\"var\", x)", "def inc(mut x: Int, y: S):", "    print(\"inc\", x)", "    x += 1",
    "@fieldwise_init", "struct K(Copyable, Movable):", "    var n: Int",
    "    def __deinit__(deinit self):", "        print(\"del K\", self.n)",
    "def eat(mut x: Int, var k: K):", "    print(\"eat\", x, k.n)", "    x += 1",
    "struct KC(ImplicitlyCopyable):", "    var n: Int", "    def __init__(out self, n: Int):",
    "        self.n = n", "    def __deinit__(deinit self):",
    "        print(\"del KC\", self.n)", "def eatc(mut x: Int, var k: KC):",
    "    print(\"eatc\", x, k.n)", "    x += 1", "struct RS(Movable):", "    var a: Int",
    "    def __init__(out self):", "        self.a = 0",
    "    def __getitem__(ref self, i: Int) -> ref[self] Int:", "        print(\"rsget\", i)",
    "        return self.a", "    def __setitem__(mut self, i: Int, v: Int):",
    "        print(\"rsset\", i, v)", "        self.a = v", "def main():"]

private def runOf (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)

private def rejects (ls : List String) (c : CheckError → Bool) : Bool :=
  (runOf ls).any fun | .rejected ⟨_, e⟩ => c e | _ => false


-- A subscript whose getter returns a reference and whose struct has no
-- setter is a place under a field or an element too: an assignment calls
-- the getter before its value.
#guard runOf
    ["    var l = L()", "    l[p(0)][p(1)] = p(7)", "    print(l.xs[1])"] ==
  some (.finished
    ["p 0", "lget 0", "p 1", "p 7", "7"])
#guard runOf
    ["    var hh = H()", "    hh[p(0)].n = p(7)", "    print(hh.e.n)"] ==
  some (.finished
    ["p 0", "hget 0", "p 7", "7"])

-- A method of the element that a getter gives takes the getter's result as
-- its receiver: a `mut` one is stored back by the setter, or is the
-- reference the getter returns.
#guard runOf
    ["    var u = U()", "    u[0].bump()", "    print(u.e.n)"] ==
  some (.finished
    ["uget 0", "bump 1", "uset 0 2", "2"])
#guard runOf
    ["    var hh = H()", "    hh[0].bump()", "    print(hh.e.n)"] ==
  some (.finished
    ["hget 0", "bump 1", "2"])
#guard runOf
    ["    var hh = H()", "    var u = U()", "    hh[0].show()", "    u[0].show()"] ==
  some (.finished
    ["hget 0", "show 1", "uget 0", "show 1"])

-- Overload resolution takes a subscript that a setter stores back as a
-- place: passed `mut`, it fits, and a `read` parameter costs it nothing; a
-- subscript with no setter is a value.
#guard runOf
    ["    var s = S()", "    g(s[0], \"a\")", "    print(s.a)"] ==
  some (.finished
    ["sget 0", "gI 0 a", "sset 0 1", "1"])
#guard runOf
    ["    var s = S()", "    h(s[0])"] ==
  some (.finished
    ["sget 0", "read 0"])
#guard rejects
    ["    var v = V()", "    h(v[0])"]
  (· matches .ambiguousCall ..)

-- A `mut` receiver that is a getter's value, with no setter or of an
-- immutable struct, is rejected.
#guard rejects
    ["    var v = VE()", "    v[0].bump()"]
  (· matches .immutablePlace _)
#guard rejects
    ["    var u = U()", "    bumpIn(u)", "def bumpIn(u: U):", "    u[0].bump()"]
  (· matches .immutablePlace _)

-- An element of an element of an `Int` reads both indices again once the
-- call is done, so what the inner index reads lives until then.
#guard runOf
    ["    var n = 5", "    var a = S()", "    var b = S()", "    inc(n[a[0]][b[0]], a^)",
      "    print(n)"] ==
  some (.finished
    ["sget 0", "sget 0", "inc 5", "sget 0", "sget 0", "sget 0", "6"])
#guard runOf
    ["    var n = 5", "    var a = S()", "    var b = S()", "    inc(n[a[0]][b[0]], a)",
      "    print(n)"] ==
  some (.finished
    ["sget 0", "sget 0", "inc 5", "sget 0", "sget 0", "sget 0", "6"])

-- A getter that returns a reference runs again when its struct has a
-- setter, so `k` lives until then and `eatc` takes a copy.
#guard runOf
    ["    var n = 5", "    var r = RS()", "    var k = KC(0)", "    eatc(n[r[k.n]], k)",
      "    print(n)"] ==
  some (.finished
    ["rsget 0", "eatc 5 0", "del KC 0", "del KC 0", "rsget 0", "6"])

-- A getter with no setter in the index runs once, so what it reads is not
-- read again: `k` may move into `eat`, and dies before `eatc` runs, once
-- `eatc` has its copy.
#guard runOf
    ["    var n = 5", "    var v = V()", "    var k = K(0)", "    eat(n[v[k.n]], k^)",
      "    print(n)"] ==
  some (.finished
    ["vget 0", "eat 5 0", "del K 0", "6"])
#guard runOf
    ["    var n = 5", "    var v = V()", "    var k = KC(0)", "    eatc(n[v[k.n]], k)",
      "    print(n)"] ==
  some (.finished
    ["vget 0", "del KC 0", "eatc 5 0", "del KC 0", "6"])

end MojoGrimoireTest.Parse.ElementPlaces
