import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the value that an assignment replaces in a place the function does
not own (#251). The old value of a `mut` parameter, `self` among them, dies
at its last use, as a local variable's does, and the parameter lives until
the function returns. The old value that a reference bound with `ref`
points to dies once the operands of the call that builds the new value are
read, unless the call takes it by reference. Each expected outcome is the
compiler's. The programs are parsed from text, one line per string, after
the shared declarations.
-/

namespace MojoGrimoireTest.Elab.Replaced

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoire.Elab

/-- The declarations every program starts with. -/
private def decls : List String := [
  "struct Res(Movable):",
  "    var id: Int",
  "    def __init__(out self, id: Int):",
  "        print(\"init\", id)",
  "        self.id = id",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.id)",
  "    def reset(mut self):",
  "        self = Res(peek(self) + 1)",
  "def peek(r: Res) -> Int:",
  "    print(\"peek\", r.id)",
  "    return r.id",
  "def same(r: Res) -> Res:",
  "    print(\"same\", r.id)",
  "    return Res(r.id + 100)",
  "def side(k: Int) -> Int:",
  "    print(\"side\", k)",
  "    return k",
  "def bymut(mut o: Res):",
  "    o = Res(peek(o) + 1)",
  "def later(mut o: Res):",
  "    print(\"use\", o.id)",
  "    print(\"mid\")",
  "    o = Res(side(5))",
  "def unread(mut o: Res):",
  "    print(\"start\")",
  "    o = Res(6)",
  "def kept(mut o: Res):",
  "    print(\"use\", o.id)",
  "def loop(mut o: Res):",
  "    var i = 0",
  "    while o.id < 3:",
  "        print(\"body\", i)",
  "        o = Res(o.id + 1 + i)",
  "        i += 1"]

/-- Parses a `main` whose body is the lines `ls`, after the declarations. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

/-- The elaborated body of the function `f`. -/
private def elabOf (f : Name) : Option (List Stmt) :=
  (prog ["    pass"]).bind fun p => (findFun (elabProgram p) f).map (·.body)

/-- The elaborated body of `main`, whose body is the lines `ls`. -/
private def elabMain (ls : List String) : Option (List Stmt) :=
  (prog ls).bind fun p => (findFun (elabProgram p) "main").map (·.body)

private def o : Place := .var "o"

-- `o = Res(peek(o) + 1)` with a `mut` parameter `o`: `peek`'s call destroys
-- the old value once done, before the new one is built.
#guard elabOf "bymut" matches some [.assign (.var "o")
  (.call "Res" [.binary .add (.withDrops (.call "peek" [.place (.var "o")]) [] [.var "o"] []) _])]
#guard inMain ["    var o = Res(1)", "    bymut(o)", "    print(o.id)"] ==
  some (.finished ["init 1", "peek 1", "drop 1", "init 2", "2", "drop 2"])

-- The same through `mut self`.
#guard inMain ["    var o = Res(1)", "    o.reset()", "    print(o.id)"] ==
  some (.finished ["init 1", "peek 1", "drop 1", "init 2", "2", "drop 2"])

-- Last used by an earlier statement, the old value dies right after it.
#guard elabOf "later" ==
  some [.print [.str "use", .place (.field o "id")], .drop o, .print [.str "mid"],
    .assign o (.call "Res" [.call "side" [.int 5]])]
#guard inMain ["    var o = Res(1)", "    later(o)", "    print(o.id)"] ==
  some (.finished ["init 1", "use 1", "drop 1", "mid", "side 5", "init 5", "5", "drop 5"])

-- Never read, it dies before the body runs.
#guard elabOf "unread" ==
  some [.drop o, .print [.str "start"], .assign o (.call "Res" [.int 6])]
#guard inMain ["    var o = Res(1)", "    unread(o)", "    print(o.id)"] ==
  some (.finished ["init 1", "drop 1", "start", "init 6", "6", "drop 6"])

-- Never replaced, it is the caller's to destroy.
#guard elabOf "kept" == some [.print [.str "use", .place (.field o "id")]]

-- In a loop, each value dies once the assigned expression has read it.
#guard inMain ["    var o = Res(1)", "    loop(o)", "    print(o.id)"] ==
  some (.finished ["init 1", "body 0", "drop 1", "init 2", "body 1", "drop 2", "init 4",
    "4", "drop 4"])

private def r : Place := .var "r"

-- Through a reference bound with `ref`, the old value dies once the
-- operands of the call that builds the new one are read.
#guard elabMain ["    var s = Res(1)", "    ref r = s", "    r = Res(side(3))",
    "    print(s.id)"] matches
  some [_, _, .assign (.var "r") (.withDrops (.call "Res" [.call "side" [.int 3]])
    [.var "r"] [] []), _, _]
#guard inMain ["    var s = Res(1)", "    ref r = s", "    print(\"use\", r.id)",
    "    print(\"mid\")", "    r = Res(side(3))", "    print(s.id)"] ==
  some (.finished ["init 1", "use 1", "mid", "side 3", "drop 1", "init 3", "3", "drop 3"])
#guard inMain ["    var s = Res(1)", "    ref r = s", "    r = Res(peek(r) + side(4))",
    "    print(s.id)"] ==
  some (.finished ["init 1", "peek 1", "side 4", "drop 1", "init 5", "5", "drop 5"])

-- A call that takes it by reference destroys it once the new value is
-- stored.
#guard elabMain ["    var s = Res(1)", "    ref r = s", "    r = same(r)", "    print(s.id)"]
  matches some [_, _, .assign (.var "r") (.call "same" [.place (.var "r")]), _, _]
#guard inMain ["    var s = Res(1)", "    ref r = s", "    r = same(r)", "    print(s.id)"] ==
  some (.finished ["init 1", "same 1", "init 101", "drop 1", "101", "drop 101"])

end MojoGrimoireTest.Elab.Replaced
