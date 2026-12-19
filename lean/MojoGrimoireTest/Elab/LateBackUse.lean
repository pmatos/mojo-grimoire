import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the write-back of a subscript read late passed `mut` on every
call form (#1582): the write-back reads the index again once the call is
done, before what the index last uses dies, so another argument is not
that use's last; a method, a construction and a function value write back
as a function does; temporaries die the last first when a call raises;
and a subscript of an immutable receiver is rejected once the whole call
matches. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/operand-order/` records it.
-/

namespace MojoGrimoireTest.Elab.LateBackUse

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `D` prints its number when it dies; `U`'s getter and setter print, with
an `Int` index; `W.inc`, `C` and `inc` add a `D`'s number to a `mut`
`Int`. -/
private def declsA : List String :=
  ["struct D(Copyable, Movable):", "    var n: Int", "    def __init__(out self, n: Int):",
    "        self.n = n", "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
    "@fieldwise_init", "struct T(ImplicitlyCopyable):", "    var n: Int", "struct U(Movable):",
    "    var a: Int", "    def __init__(out self):", "        self.a = 1",
    "    def __getitem__(self, i: Int) -> Int:", "        print(\"get\", i)",
    "        return self.a", "    def __setitem__(mut self, i: Int, v: Int):",
    "        print(\"set\", i, v)", "        self.a = v", "struct Z(Movable):", "    var a: Int",
    "    def __init__(out self):", "        self.a = 0",
    "    def __getitem__(self, i: Int) -> Int:", "        print(\"zget\", i)",
    "        return self.a", "    def __setitem__(mut self, i: Int, v: Int):",
    "        self.a = v", "struct W(Movable):", "    var z: Int", "    def __init__(out self):",
    "        self.z = 0", "    def inc(self, mut a: Int, d: D):", "        a += d.n",
    "        print(\"inc\", a)", "struct C(Movable):", "    var n: Int",
    "    def __init__(out self, mut a: Int, d: D):", "        a += d.n", "        self.n = a",
    "        print(\"C\", a)", "def inc(mut a: Int, d: D):", "    a += d.n",
    "    print(\"inc\", a)", "def add(mut a: Int, b: Int):", "    print(\"add\", a, b)",
    "    a += b", "def eat(mut a: Int, var t: T):", "    a += 1", "    print(\"eat\", a, t.n)",
    "def two(mut a: Int, mut b: Int, d: D):", "    print(\"two\", a, b, d.n)", "    a += 1",
    "    b += 2", "def g(mut x: String, y: Int):", "    print(x, y)",
    "def g2(mut x: Int, y: String):", "    print(x, y)", "def main() raises:", "    var u = U()",
    "    var w = W()"]

/-- `K` and `T` print their number when they die; `S` holds a `T`, takes a
`K` as its index and its setter raises at 8; `W.boom`, `C` and `boom`
raise after changing their `mut` argument. -/
private def declsK : List String :=
  ["@fieldwise_init", "struct K(Movable):", "    var v: Int", "    def __deinit__(deinit self):",
    "        print(\"delK\", self.v)", "struct T(ImplicitlyCopyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __deinit__(deinit self):", "        print(\"delT\", self.n)", "struct S(Movable):",
    "    var t: T", "    def __init__(out self):", "        self.t = T(1)",
    "    def __getitem__(self, k: K) -> T:", "        print(\"get\", k.v)",
    "        return self.t", "    def __setitem__(mut self, k: K, v: T) raises:",
    "        print(\"set\", k.v, v.n)", "        if k.v == 8:", "            raise Error(\"s\")",
    "        self.t.n = v.n", "struct W(Movable):", "    var k: Int",
    "    def __init__(out self):", "        self.k = 0", "    def boom(self, mut t: T) raises:",
    "        t.n += 10", "        print(\"boom\", t.n)", "        raise Error(\"x\")",
    "struct C(Movable):", "    var k: Int", "    def __init__(out self, mut t: T) raises:",
    "        t.n += 10", "        print(\"C\", t.n)", "        raise Error(\"x\")",
    "def mk(v: Int) -> K:", "    print(\"mk\", v)", "    return K(v)",
    "def boom(mut t: T) raises:", "    t.n += 10", "    print(\"boom\", t.n)",
    "    raise Error(\"y\")", "def two(mut a: T, mut b: T) raises:", "    a.n += 10",
    "    b.n += 20", "    print(\"two\", a.n, b.n)", "def twoR(mut a: T, mut b: T) raises:",
    "    a.n += 10", "    b.n += 20", "    print(\"twoR\", a.n, b.n)", "    raise Error(\"c\")",
    "def main() raises:", "    var s = S()", "    var r = S()", "    var w = W()"]

/-- Parses and runs the program of the declarations `ds` and the lines `ls`. -/
private def runOf (ds ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (ds ++ ls))).toOption.map (run · 100000)

private def rejects (ds ls : List String) (c : CheckError → Bool) : Bool :=
  (runOf ds ls).any fun | .rejected ⟨_, e⟩ => c e | _ => false

-- The write-back reads the index again once the call is done, so what
-- it reads lives until then, even when another argument reads it last: it
-- dies in its own write-back, a `var` argument copies it, and a transfer
-- leaves it uninitialized for the write-back.
#guard runOf declsA
    ["    var d = D(0)", "    inc(u[d.n], d)", "    print(\"end\", u.a)"] ==
  some (.finished
    ["get 0", "inc 1", "del 0", "set 0 1", "end 1"])
#guard runOf declsA
    ["    var n = 5", "    var d = D(0)", "    inc(n[d.n], d)", "    print(n)"] ==
  some (.finished
    ["inc 5", "del 0", "5"])
#guard runOf declsA
    ["    var n = 5", "    var t = T(0)", "    eat(n[t.n], t)", "    print(n)"] ==
  some (.finished
    ["eat 6 0", "6"])
#guard rejects declsA
    ["    var n = 5", "    var t = T(0)", "    eat(n[t.n], t^)", "    print(n)"]
  (· matches .uninitializedUse _)
#guard runOf declsA
    ["    var x = U()", "    var d = D(0)", "    var e = D(1)", "    two(u[d.n], x[e.n], d)",
      "    print(\"end\", u.a, x.a)"] ==
  some (.finished
    ["get 0", "get 1", "two 1 1 0", "del 1", "set 1 3", "del 0", "set 0 2", "end 2 3"])
#guard runOf declsA
    ["    var n = 5", "    var z = Z()", "    add(n[z[0]], z[1])", "    print(n)"] ==
  some (.finished
    ["zget 1", "zget 0", "add 5 0", "zget 0", "5"])
#guard runOf declsA
    ["    var d = D(0)", "    var e = D(7)", "    two(u[d.n], u[0], e)",
      "    print(\"end\", u.a)"] ==
  some (.finished
    ["get 0", "get 0", "two 1 1 7", "del 7", "set 0 3", "del 0", "set 0 2", "end 2"])

-- A method, a construction and a function value write back as a
-- function does: what the call last uses dies before the write-back.
#guard runOf declsA
    ["    var k = D(0)", "    var e = D(8)", "    w.inc(u[k.n], e)", "    print(\"end\", u.a)"] ==
  some (.finished
    ["get 0", "inc 9", "del 8", "del 0", "set 0 9", "end 9"])
#guard runOf declsA
    ["    var k = D(0)", "    var e = D(8)", "    var c = C(u[k.n], e)",
      "    print(\"end\", u.a, c.n)"] ==
  some (.finished
    ["get 0", "C 9", "del 8", "del 0", "set 0 9", "end 9 9"])
#guard runOf declsA
    ["    var k = D(0)", "    var e = D(8)", "    var f = inc", "    f(u[k.n], e)",
      "    print(\"end\", u.a)"] ==
  some (.finished
    ["get 0", "inc 9", "del 8", "del 0", "set 0 9", "end 9"])
#guard runOf declsA
    ["    var n = 5", "    var e = D(8)", "    var z = Z()", "    w.inc(n[z[0]], e)",
      "    print(\"end\", n)"] ==
  some (.finished
    ["zget 0", "inc 13", "del 8", "zget 0", "end 13"])

-- A subscript of an immutable receiver passed `mut` is rejected only once
-- the whole call matches: a misfit of any argument comes first.
#guard rejects declsA
    ["    f(u)", "def f(s: U):", "    g(s[0], 3)"]
  (· matches .typeMismatch ..)
#guard rejects declsA
    ["    f(u)", "def f(s: U):", "    g2(s[0], 3)"]
  (· matches .typeMismatch ..)
#guard rejects declsA
    ["    f(u)", "def f(s: U):", "    g2(s[0], \"a\")"]
  (· matches .immutablePlace _)

-- A method, a construction and a function value that raise destroy the
-- temporary of a subscript read late passed `mut`, then its index's.
#guard runOf declsK
    ["    try:", "        w.boom(s[mk(3)])", "    except e:", "        print(\"caught\", e)",
      "    print(\"end\", s.t.n)"] ==
  some (.finished
    ["delT 1", "mk 3", "get 3", "boom 11", "delT 11", "delK 3", "caught x", "end 1", "delT 1"])
#guard runOf declsK
    ["    try:", "        var c = C(s[mk(3)])", "        print(c.k)", "    except e:",
      "        print(\"caught\", e)", "    print(\"end\", s.t.n)"] ==
  some (.finished
    ["delT 1", "mk 3", "get 3", "C 11", "delT 11", "delK 3", "caught x", "end 1", "delT 1"])
#guard runOf declsK
    ["    try:", "        var f = boom", "        f(s[mk(3)])", "    except e:",
      "        print(\"caught\", e)", "    print(\"end\", s.t.n)"] ==
  some (.finished
    ["delT 1", "mk 3", "get 3", "boom 11", "delT 11", "delK 3", "caught y", "end 1", "delT 1"])

-- When the callee raises, the temporaries die the last first, then the
-- temporaries of their indices; a setter that raises destroys its own
-- temporary and index first.
#guard runOf declsK
    ["    try:", "        twoR(s[mk(8)], r[mk(2)])", "    except e:",
      "        print(\"caught\", e)", "    print(\"end\", s.t.n, r.t.n)"] ==
  some (.finished
    ["mk 8", "mk 2", "get 8", "get 2", "twoR 11 21", "delT 21", "delT 11", "delK 2", "delK 8",
      "caught c", "end 1 1", "delT 1", "delT 1"])
#guard runOf declsK
    ["    try:", "        two(s[mk(1)], r[mk(8)])", "    except e:",
      "        print(\"caught\", e)", "    print(\"end\", s.t.n, r.t.n)"] ==
  some (.finished
    ["mk 1", "mk 8", "get 1", "get 8", "two 11 21", "set 8 21", "delT 21", "delK 8", "delT 11",
      "delK 1", "caught s", "end 1 1", "delT 1", "delT 1"])

end MojoGrimoireTest.Elab.LateBackUse
