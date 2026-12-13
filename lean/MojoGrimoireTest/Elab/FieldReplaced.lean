import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a field's replaced value, which dies at its last use as a whole
variable's does (#396). A field that the body assigns is a slot of its own,
so the value the assignment replaces dies where it was last used, which may
be an earlier statement, in a branch or in a loop body, and the value of a
`var`, a `mut` or a `mut self` parameter's field does the same. A field
whose value was moved out before the assignment holds nothing to destroy
there. Each expected outcome is the compiler's. The programs are parsed
from text, one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.FieldReplaced

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoire.Elab

/-- The declarations every program starts with. -/
private def decls : List String := [
  "struct Res(Movable):",
  "    var id: Int",
  "    var go: Bool",
  "    def __init__(out self, id: Int, go: Bool):",
  "        self.id = id",
  "        self.go = go",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.id)",
  "@fieldwise_init",
  "struct Holder(Movable):",
  "    var r: Res",
  "    var k: Int",
  "    def swap(mut self, var x: Res):",
  "        print(\"go\", self.r.go)",
  "        print(\"mid\")",
  "        self.r = x^",
  "        print(\"after\", self.r.id)",
  "@fieldwise_init",
  "struct Pair(Movable):",
  "    var r: Res",
  "    var k: Int",
  "@fieldwise_init",
  "struct Wrap(Movable):",
  "    var p: Pair",
  "    var n: Int",
  "def owned(var h: Holder):",
  "    print(\"go\", h.r.go)",
  "    print(\"mid\")",
  "    h.r = Res(50, False)",
  "    print(\"after\", h.r.id)",
  "def mutated(mut h: Holder):",
  "    print(\"go\", h.r.go)",
  "    print(\"mid\")",
  "    h.r = Res(60, False)",
  "    print(\"after\", h.r.id)",
  "def peek(h: Holder) -> Int:",
  "    print(\"peek\", h.r.id)",
  "    return h.r.id"]

/-- Parses a `main` whose body is the lines `ls`, after the declarations. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

-- Straight line: the read of `h.r.go` is the old value's last use.
#guard inMain ["    var h = Holder(Res(1, True), 5)", "    print(\"go\", h.r.go)",
  "    print(\"mid\")", "    h.r = Res(10, False)", "    print(\"after\", h.r.id)"] ==
  some (.finished ["go True", "drop 1", "mid", "after 10", "drop 10"])
-- In a branch, the same.
#guard inMain ["    var h = Holder(Res(1, True), 5)", "    print(\"go\", h.r.go)",
  "    if h.k > 0:", "        print(\"mid\")", "        h.r = Res(10, False)",
  "    print(\"after\", h.r.id)"] ==
  some (.finished ["go True", "drop 1", "mid", "after 10", "drop 10"])
-- Only the filled arm has an old value to drop before the store (#775).
#guard inMain ["    var h = Holder(Res(1, True), 5)", "    var old = h.r^",
  "    print(old.id)", "    if h.k > 0:", "        h.r = Res(2, True)",
  "        print(h.r.id)", "    print(\"mid\")", "    h.r = Res(3, True)", "    print(h.r.id)"] ==
  some (.finished ["1", "drop 1", "2", "drop 2", "mid", "3", "drop 3"])
#guard inMain ["    var h = Holder(Res(1, True), 0)", "    var old = h.r^",
  "    print(old.id)", "    if h.k > 0:", "        h.r = Res(2, True)",
  "        print(h.r.id)", "    print(\"mid\")", "    h.r = Res(3, True)", "    print(h.r.id)"] ==
  some (.finished ["1", "drop 1", "mid", "3", "drop 3"])
-- Each iteration replaces the value the previous one read.
#guard inMain ["    var h = Holder(Res(1, True), 5)", "    var i = 0",
  "    while i < 2:", "        print(\"go\", h.r.go)", "        print(\"mid\")",
  "        h.r = Res(30 + i, False)", "        print(\"after\", h.r.id)", "        i += 1"] ==
  some (.finished ["go True", "drop 1", "mid", "after 30", "go False", "drop 30", "mid",
    "after 31", "drop 31"])
-- A nested field is a slot of its own.
#guard inMain ["    var w = Wrap(Pair(Res(4, True), 6), 9)", "    print(\"go\", w.p.r.go)",
  "    print(\"mid\")", "    w.p.r = Res(40, False)", "    print(\"after\", w.p.r.id)"] ==
  some (.finished ["go True", "drop 4", "mid", "after 40", "drop 40"])
-- A `var` parameter's field dies inside the function, its new value with the call.
#guard inMain ["    owned(Holder(Res(2, True), 5))"] ==
  some (.finished ["go True", "drop 2", "mid", "after 50", "drop 50"])
-- A `mut` parameter's field dies inside the function, its new value with the caller.
#guard inMain ["    var h = Holder(Res(3, True), 5)", "    mutated(h)", "    print(h.r.id)"] ==
  some (.finished ["go True", "drop 3", "mid", "after 60", "60", "drop 60"])
-- The same through `mut self`.
#guard inMain ["    var h = Holder(Res(1, True), 5)", "    h.swap(Res(11, False))",
  "    print(h.r.id)"] ==
  some (.finished ["go True", "drop 1", "mid", "after 11", "11", "drop 11"])
-- A value moved out before the assignment is the moved variable's to destroy.
#guard inMain ["    var h = Holder(Res(7, True), 5)", "    print(\"go\", h.r.go)",
  "    var old = h.r^", "    print(\"mid\")", "    h.r = Res(70, False)",
  "    print(\"after\", h.r.id, old.id)"] ==
  some (.finished ["go True", "mid", "after 70 7", "drop 7", "drop 70"])
-- A transferred value is not destroyed at the assignment.
#guard inMain ["    var h = Holder(Res(8, True), 5)", "    var g = Holder(Res(80, False), 7)",
  "    print(\"go\", h.r.go)", "    print(\"mid\")", "    h.r = g.r^",
  "    g.r = Res(81, True)", "    print(\"after\", h.r.id)"] ==
  some (.finished ["go True", "drop 8", "mid", "drop 81", "after 80", "drop 80"])
-- A value read in the assignment's own value dies once it is read; the new
-- value dies right after it when nothing uses it.
#guard inMain ["    var h = Holder(Res(9, True), 5)", "    print(\"go\", h.r.go)",
  "    h.r = Res(peek(h) + 100, False)", "    print(\"unused\")"] ==
  some (.finished ["go True", "peek 9", "drop 9", "drop 109", "unused"])

end MojoGrimoireTest.Elab.FieldReplaced
