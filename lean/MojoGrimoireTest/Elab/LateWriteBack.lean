import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the write-back of a subscript read late passed `mut` (#1582): once
the call returns, its parameters, what it last used and the temporaries of
its other arguments die, then each write-back, the last argument first,
reads its index again, which destroys what the index last used, and stores
the temporary through the setter, or into the base of an element of an
`Int`; what the setter borrows, the temporaries of its index and the
temporary of its value die after it. Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/operand-order/` records
it. The programs are parsed from text, one line per string, after the
shared declarations.
-/

namespace MojoGrimoireTest.Elab.LateWriteBack

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `D` prints its number when it dies; `U` has a getter that raises at 9
and a setter that raises at 8, each taking an `Int` index; `W` takes a `D`
as its index; `inc` adds the number of its `D` to its `mut` argument, and `add` its
second argument. -/
private def decls : List String := [
  "struct D(Copyable, Movable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "    def __del__(deinit self):",
  "        print(\"del\", self.n)",
  "struct U(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 1",
  "    def __getitem__(self, i: Int) raises -> Int:",
  "        print(\"get\", i)",
  "        if i == 9:",
  "            raise Error(\"g\")",
  "        return self.a",
  "    def __setitem__(mut self, i: Int, v: Int) raises:",
  "        print(\"set\", i, v)",
  "        if i == 8:",
  "            raise Error(\"s\")",
  "        self.a = v",
  "struct W(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 1",
  "    def __getitem__(self, k: D) -> Int:",
  "        print(\"wget\", k.n)",
  "        return self.a",
  "    def __setitem__(mut self, k: D, v: Int):",
  "        print(\"wset\", k.n, v)",
  "        self.a = v",
  "def inc(mut a: Int, d: D):",
  "    a += d.n",
  "    print(\"inc\", a)",
  "def add(mut a: Int, b: Int):",
  "    print(\"add\", a, b)",
  "    a += b",
  "def two(mut a: Int, mut b: Int):",
  "    print(\"two\", a, b)",
  "    a += 1",
  "    b += 2",
  "def main() raises:",
  "    var u = U()",
  "    var w = W()"]

/-- Parses and runs the program of the declarations `ds` and the lines `ls`. -/
private def runOf (ds ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (ds ++ ls))).toOption.map (run · 100000)

private def inMain (ls : List String) : Option Outcome := runOf decls ls

-- What the call last uses, and the temporaries of its other arguments, die
-- before the setter; what the setter borrows dies after it.
#guard inMain ["    var k = D(3)", "    var e = D(8)", "    inc(w[k], e)", "    print(\"end\", w.a)"] ==
  some (.finished ["wget 3", "inc 9", "del 8", "wset 3 9", "del 3", "end 9"])
#guard inMain ["    inc(u[0], D(2))", "    print(\"end\", u.a)"] ==
  some (.finished ["get 0", "inc 3", "del 2", "set 0 3", "end 3"])
#guard inMain ["    try:", "        inc(u[8], D(2))", "    except e:", "        print(\"caught\", e)",
    "    print(\"end\", u.a)"] ==
  some (.finished ["get 8", "inc 3", "del 2", "set 8 3", "caught s", "end 1"])

-- What the index reads by value dies when the index is read again, before
-- the setter, after the call's own drops; the last argument writes back first.
#guard inMain ["    var d = D(0)", "    var e = D(5)", "    inc(u[d.n], e)", "    print(\"end\", u.a)"] ==
  some (.finished ["get 0", "inc 6", "del 5", "del 0", "set 0 6", "end 6"])
#guard inMain ["    var x = U()", "    var d = D(3)", "    var e = D(4)", "    two(u[d.n], x[e.n])",
    "    print(\"end\", u.a, x.a)"] ==
  some (.finished ["get 3", "get 4", "two 1 1", "del 4", "set 4 3", "del 3", "set 3 2", "end 2 3"])

-- An index that another argument reads lives until it is read again, in
-- the element of an `Int` too.
#guard inMain ["    var n = 5", "    var d = D(0)", "    add(n[d.n], d.n + 1)", "    print(n)"] ==
  some (.finished ["add 5 1", "del 0", "6"])
#guard inMain ["    var d = D(0)", "    add(u[d.n], d.n + 1)", "    print(u.a)"] ==
  some (.finished ["get 0", "add 1 1", "del 0", "set 0 2", "2"])

-- A getter that raises destroys the temporaries made before it.
#guard inMain ["    try:", "        inc(u[9], D(1))", "    except e:", "        print(\"caught\", e)",
    "    print(\"end\", u.a)"] ==
  some (.finished ["get 9", "del 1", "caught g", "end 1"])

/-- `K` and `T` print their number when they die; `S` holds a `T` and takes
a `K` as its index. -/
private def keyDecls : List String := [
  "@fieldwise_init",
  "struct K(Movable):",
  "    var v: Int",
  "    def __del__(deinit self):",
  "        print(\"del K\", self.v)",
  "struct T(ImplicitlyCopyable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "    def __del__(deinit self):",
  "        print(\"del T\", self.n)",
  "struct S(Movable):",
  "    var t: T",
  "    def __init__(out self):",
  "        self.t = T(1)",
  "    def __getitem__(self, k: K) -> T:",
  "        print(\"get\", k.v)",
  "        return self.t",
  "    def __setitem__(mut self, k: K, v: T):",
  "        print(\"set\", k.v, v.n)",
  "        self.t = v",
  "def mk(v: Int) -> K:",
  "    print(\"mk\", v)",
  "    return K(v)",
  "def bump(mut t: T):",
  "    t.n += 10",
  "    print(\"bump\", t.n)",
  "def boom(mut t: T) raises:",
  "    t.n += 10",
  "    print(\"boom\", t.n)",
  "    raise Error(\"x\")",
  "def main() raises:",
  "    var s = S()"]

-- The temporary of the index lives until the setter is done, and the
-- temporary of the value dies after the setter, before the index's.
#guard runOf keyDecls ["    bump(s[mk(1)])", "    print(\"after\", s.t.n)"] ==
  some (.finished ["mk 1", "get 1", "bump 11", "del T 1", "set 1 11", "del T 11", "del K 1",
    "after 11", "del T 11"])
#guard runOf keyDecls ["    try:", "        boom(s[K(2)])", "    except e:", "        print(\"caught\", e)",
    "    print(\"after\", s.t.n)"] ==
  some (.finished ["get 2", "boom 11", "del T 11", "del K 2", "caught x", "after 1", "del T 1"])

end MojoGrimoireTest.Elab.LateWriteBack
