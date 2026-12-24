import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the parts of a value that dies field by field: `self` in
`__deinit__` and a `deinit self` parameter of a method. A part inside a
field that the body assigns, `self.a.x`, is a slot below the field's, so
its old value dies at its own last use (#916). A reference bound to all
of such a value keeps alive only the fields used through it, and a field
read through it dies in the order the operation reads it (#917). Each
expected outcome is the compiler's. The programs are parsed from text,
one line per string: the declarations, a `W` whose `__deinit__` body or
`m(deinit self)` body is given, and a `main`.
-/

namespace MojoGrimoireTest.Elab.DyingParts

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations every program starts with. -/
private def decls : List String := [
  "struct C(ImplicitlyCopyable):",
  "    var id: Int",
  "    def __init__(out self, id: Int):",
  "        self.id = id",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.id)",
  "struct In(Movable):",
  "    var x: C",
  "    var y: C",
  "    def __init__(out self, var x: C, var y: C):",
  "        self.x = x^",
  "        self.y = y^",
  "def pick(c: Bool, ref a: C, ref b: C) -> ref[a, b] C:",
  "    if c:",
  "        return a",
  "    return b",
  "struct W(Movable):",
  "    var a: In",
  "    var b: C",
  "    def __init__(out self, var a: In, var b: C):",
  "        self.a = a^",
  "        self.b = b^"]

private def indent (ls : List String) : List String := ls.map ("        " ++ ·)

/-- Runs a program whose `W.__deinit__` has the body `ls`. -/
private def inDeinit (ls : List String) : Option Outcome :=
  let src := decls ++ "    def __deinit__(deinit self):" :: indent ls ++
    ["def main():", "    var w = W(In(C(1), C(2)), C(3))", "    print(\"made\", w.b.id)",
     "    print(\"end\")"]
  (parse ("\n".intercalate src)).toOption.map (run · 100000)

/-- Runs a program whose `W.m(deinit self)` has the body `ls`. -/
private def inMethod (ls : List String) : Option Outcome :=
  let src := decls ++ ["    def __deinit__(deinit self):", "        print(\"wdrop\")",
    "    def m(deinit self):"] ++ indent ls ++
    ["def main():", "    var w = W(In(C(1), C(2)), C(3))", "    w^.m()", "    print(\"end\")"]
  (parse ("\n".intercalate src)).toOption.map (run · 100000)

-- #1538: at a store into an element of an `Int`, the field that holds the
-- target dies last, though the index reads it before the value is read.
#guard inMethod ["self.a.x.id[self.a.y.id - 2] = self.b.id", "print(\"tail\")"] ==
  some (.finished ["drop 3", "drop 3", "drop 2", "tail", "end"])
-- What the index reads dies before what the store reads of the value.
#guard inMethod ["var k = 5", "k[self.b.id - 3] = self.a.x.id", "print(\"tail\", k)"] ==
  some (.finished ["drop 3", "drop 1", "drop 2", "tail 1", "end"])
-- #916: the old value of `self.a.x` dies at its last use, not at the assignment.
#guard inMethod ["print(\"x\", self.a.x.id)", "print(\"mid\", self.b.id)", "self.a.x = C(9)",
  "print(\"after\", self.a.y.id)", "print(\"tail\")"] ==
  some (.finished ["x 1", "drop 1", "mid 3", "drop 3", "after 2", "drop 9", "drop 2", "tail",
    "end"])
#guard inDeinit ["print(\"x\", self.a.x.id)", "print(\"mid\", self.b.id)", "self.a.x = C(9)",
  "print(\"after\", self.a.y.id)", "print(\"tail\")"] ==
  some (.finished ["made 3", "x 1", "drop 1", "mid 3", "drop 3", "after 2", "drop 9", "drop 2",
    "tail", "end"])
-- #916: replaced before any use, the old value dies before the body runs.
#guard inMethod ["print(\"start\")", "self.a.x = C(9)", "print(\"after\", self.a.y.id, self.a.x.id)",
  "print(\"tail\")"] ==
  some (.finished ["drop 1", "drop 3", "start", "after 2 9", "drop 9", "drop 2", "tail", "end"])
-- #917: a field never used through `r` dies before the body runs.
#guard inMethod ["ref r = self", "print(\"start\")", "print(\"x\", r.a.x.id)", "print(\"tail\")"] ==
  some (.finished ["drop 3", "start", "x 1", "drop 1", "drop 2", "tail", "end"])
#guard inDeinit ["ref r = self", "print(\"start\")", "print(\"x\", r.a.x.id)", "print(\"tail\")"] ==
  some (.finished ["made 3", "drop 3", "start", "x 1", "drop 1", "drop 2", "tail", "end"])
-- #917: each field read through `r` dies after its own last use.
#guard inMethod ["ref r = self", "print(\"start\")", "print(\"x\", r.a.x.id)",
  "print(\"b\", r.b.id)", "print(\"tail\")"] ==
  some (.finished ["start", "x 1", "drop 1", "drop 2", "b 3", "drop 3", "tail", "end"])
#guard inDeinit ["ref r = self", "print(\"start\")", "print(\"x\", r.a.x.id)",
  "print(\"b\", r.b.id)", "print(\"tail\")"] ==
  some (.finished ["made 3", "start", "x 1", "drop 1", "drop 2", "b 3", "drop 3", "tail", "end"])
-- #917: a write through `r` to a field needs only that field.
#guard inMethod ["ref r = self", "print(\"x\", r.a.x.id)", "r.b = C(7)", "print(\"tail\")"] ==
  some (.finished ["x 1", "drop 1", "drop 2", "drop 3", "drop 7", "tail", "end"])

-- #799: fields used for the last time together die in operand order.
#guard inDeinit ["print(self.b.id, self.a.x.id)"] ==
  some (.finished ["made 3", "3 1", "drop 3", "drop 1", "drop 2", "end"])
#guard inDeinit ["print(self.a.x.id, self.b.id)"] ==
  some (.finished ["made 3", "1 3", "drop 1", "drop 2", "drop 3", "end"])

-- #1001: the returned reference keeps both fields alive until its last
-- use. The whole origin b dies before a, of which only x was an origin.
#guard inMethod ["ref r = pick(True, self.a.x, self.b)", "print(\"start\")",
  "print(\"r\", r.id)", "print(\"tail\")"] ==
  some (.finished ["start", "r 1", "drop 3", "drop 1", "drop 2", "tail", "end"])
#guard inDeinit ["ref r = pick(True, self.a.x, self.b)", "print(\"start\")",
  "print(\"r\", r.id)", "print(\"tail\")"] ==
  some (.finished ["made 3", "start", "r 1", "drop 3", "drop 1", "drop 2", "tail", "end"])
#guard inMethod ["ref s = self", "if s.b.id == 3:", "    ref r = pick(True, s.a.x, s.b)",
  "    print(\"r\", r.id)", "else:", "    ref r = s.a", "    print(r.x.id)"] ==
  some (.finished ["r 1", "drop 3", "drop 1", "drop 2", "end"])

-- #1538: the order of the origins of one reference. The last step decides
-- first: none, an element of a list, a field. Then what it starts from does,
-- so that an element of an inner list comes before one of an outer list.
open MojoGrimoire.Elab in
#guard
  let a := [MojoGrimoire.Elab.OriginStep.field "a"]
  let zs := [MojoGrimoire.Elab.OriginStep.field "zs"]
  let sorted : List (List MojoGrimoire.Elab.OriginStep) := [[], .element :: .element :: a, .element :: a, .element :: zs,
    a, zs, .field "w" :: .element :: a, .field "b" :: a, .field "a" :: zs]
  (sorted.zip sorted.tail).all fun (p, q) => compareOrigins p q == .lt && compareOrigins q p == .gt

end MojoGrimoireTest.Elab.DyingParts
