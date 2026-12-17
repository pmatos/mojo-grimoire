import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of where the old value that an assignment replaces dies when the
operation at the top of the assigned value reads it (#252). The old value
of a whole variable dies with the values that the operation last uses, in
the place of its variable among them, and the new value, when it is not
used again, after them all; a field's in the place of its variable; an
element's and the value a reference bound with `ref` points to when the
new value is stored, after them all. Each expected outcome is the
compiler's. The programs are parsed from text, one line per string, after
the shared declarations.
-/

namespace MojoGrimoireTest.Elab.Store

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoire.Elab

/-- The declarations every program starts with. -/
private def decls : List String := [
  "struct T(ImplicitlyCopyable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        print(\"init\", n)",
  "        self.n = n",
  "    def __deinit__(deinit self):",
  "        print(\"del\", self.n)",
  "    def __add__(self, o: T) -> T:",
  "        return T(self.n + o.n)",
  "struct H(Movable):",
  "    var u: T",
  "    var v: T",
  "    def __init__(out self, var u: T, var v: T):",
  "        self.u = u^",
  "        self.v = v^",
  "def first(a: T, b: T) -> T:",
  "    print(\"first\", a.n, b.n)",
  "    return a",
  "def same(ref a: T) -> ref [a] T:",
  "    return a",
  "def mk(k: Int) -> T:",
  "    return T(k)",
  "def take2(var x: T, y: T) -> T:",
  "    return T(x.n + y.n + 1000)",
  "def f(var y: T):",
  "    var b = T(5)",
  "    y = first(y, b)",
  "    print(\"end f\")"]

/-- Parses a `main` whose body is the lines `ls`, after the declarations. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

-- `b`, declared after `a`, dies before `a`'s old value.
#guard inMain ["    var a = T(1)", "    var b = T(5)", "    a = first(a, b)", "    print(a.n)"] ==
  some (.finished ["init 1", "init 5", "first 1 5", "del 5", "del 1", "1", "del 1"])
-- Declared before `a`, it dies after `a`'s old value.
#guard inMain ["    var b = T(5)", "    var a = T(1)", "    a = first(a, b)", "    print(a.n)"] ==
  some (.finished ["init 5", "init 1", "first 1 5", "del 1", "del 5", "1", "del 1"])
-- The new value, not used again, dies after them all.
#guard inMain ["    var b = T(5)", "    var a = T(1)", "    a = a + b", "    print(\"end\")"] ==
  some (.finished ["init 5", "init 1", "init 6", "del 1", "del 5", "del 6", "end"])
-- Read by a nested call, the old value dies after it, after its temporary.
#guard inMain ["    var a = T(1)", "    var b = T(5)", "    a = first(a, mk(7)) + b",
    "    print(a.n)"] ==
  some (.finished ["init 1", "init 5", "init 7", "first 1 7", "del 7", "del 1", "init 6",
    "del 1", "del 5", "6", "del 6"])
-- A field's old value dies in the place of its variable.
#guard inMain ["    var h = H(T(1), T(2))", "    var b = T(5)", "    h.u = first(h.u, b)",
    "    print(h.u.n)"] ==
  some (.finished ["init 1", "init 2", "init 5", "first 1 5", "del 5", "del 1", "1", "del 1",
    "del 2"])
#guard inMain ["    var b = T(5)", "    var h = H(T(1), T(2))", "    h.u = first(h.u, b)",
    "    print(h.u.n)"] ==
  some (.finished ["init 5", "init 1", "init 2", "first 1 5", "del 1", "del 5", "1", "del 1",
    "del 2"])
-- An element's old value dies when the new one is stored.
#guard inMain ["    var b = T(5)", "    var l = [T(1), T(2)]", "    l[0] = first(l[0], b)",
    "    print(l[0].n)"] ==
  some (.finished ["init 5", "init 1", "init 2", "first 1 5", "del 5", "del 1", "1", "del 1",
    "del 2"])
-- With a value that a call returns by reference, the list and what the
-- reference points into die in the order of their declarations (#1538).
#guard inMain ["    var a = T(1)", "    var l = [T(2), T(3)]", "    l[0] = same(a)",
    "    print(\"end\")"] ==
  some (.finished ["init 1", "init 2", "init 3", "del 2", "del 1", "del 3", "del 1", "end"])
#guard inMain ["    var l = [T(2), T(3)]", "    var a = T(1)", "    l[0] = same(a)",
    "    print(\"end\")"] ==
  some (.finished ["init 2", "init 3", "init 1", "del 2", "del 1", "del 1", "del 3", "end"])
-- So does the value a reference bound with `ref` points to.
#guard inMain ["    var t = T(2)", "    var s = T(1)", "    ref r = s", "    r = first(t, r)",
    "    print(s.n)"] ==
  some (.finished ["init 2", "init 1", "first 2 1", "del 2", "del 1", "2", "del 2"])
-- A `var` parameter's old value dies first, its new value last.
#guard inMain ["    f(T(1))"] ==
  some (.finished ["init 1", "init 5", "first 1 5", "del 1", "del 5", "del 1", "end f"])
-- Copied into a `var` parameter, the old value dies once the operands are
-- read, and the new value in the place of its variable.
#guard inMain ["    var b = T(5)", "    var a = T(1)", "    a = take2(a, b)", "    print(\"end\")"] ==
  some (.finished ["init 5", "init 1", "del 1", "del 1", "init 1006", "del 1006", "del 5",
    "end"])
-- An old value that the value does not read changes nothing: the new
-- value dies in the place of its variable.
#guard inMain ["    var b = T(5)", "    var c = T(6)", "    var a = T(1)", "    print(a.n)",
    "    a = b + c", "    print(\"end\")"] ==
  some (.finished ["init 5", "init 6", "init 1", "1", "del 1", "init 11", "del 11", "del 6",
    "del 5", "end"])
-- A value passed in registers is stored once what it used is dead. What the
-- index of an `Int` reads late dies next, then the place that is the value,
-- then the variable that holds the target, however they are declared.
#guard [["a", "b", "h"], ["h", "b", "a"], ["b", "h", "a"]].all fun order =>
  inMain (order.map (fun x => if x == "h" then "    var h = H(T(0), T(7))" else
      if x == "a" then "    var a = T(0)" else "    var b = T(5)") ++
    ["    print(\"start\")", "    h.u.n[a.n] = b.n", "    print(\"end\")"]) matches
  some (.finished [_, _, _, _, "start", "del 0", "del 5", "del 5", "del 7", "end"])

end MojoGrimoireTest.Elab.Store
