import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a part of a reference that a call returns (#1589). The call's
signature says only that the reference points somewhere in its origin, so a
part of it may lie anywhere there: all of the origin stays alive until the
reference's last use, and is read where the part is read. A value built in
place in a part of the origin may alias the part, so building one from the
part is rejected, as it is from the whole reference. The compiler takes the
part by name instead. The first and third programs depart from it (D-0033).
The second agrees with it, and the model used to stop on it.
-/

namespace MojoGrimoireTest.Elab.WholeOrigin

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- Runs the program with the lines `ls`. -/
private def runLines (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate ls)).toOption.map (run · 100000)

/-- `ref r = self.wv()` in a `deinit self` method, where `wv` returns
`ref [self] V`, and a read of `r.b` while `self` has a field `b` too. -/
private def keepsAll : List String := [
  "struct W(Movable):",
  "    var id: Int",
  "    def __init__(out self, id: Int):",
  "        self.id = id",
  "    def __deinit__(deinit self):",
  "        print(\"del\", self.id)",
  "struct V(Movable):",
  "    var b: W",
  "    def __init__(out self):",
  "        self.b = W(10)",
  "struct S(Movable):",
  "    var a: W",
  "    var b: W",
  "    var v: V",
  "    def __init__(out self):",
  "        self.a = W(1)",
  "        self.b = W(2)",
  "        self.v = V()",
  "    def wv(ref self) -> ref [self] V:",
  "        return self.v",
  "    def go(deinit self):",
  "        ref r = self.wv()",
  "        print(\"a\", self.a.id)",
  "        print(\"r\", r.b.id)",
  "def main():",
  "    var s = S()",
  "    s^.go()"]

-- All of `self` lives until `r.b` is read; the fields then die in order.
#guard runLines keepsAll == some (.finished ["a 1", "r 10", "del 1", "del 2", "del 10"])

/-- `q = s.v.b.copy()` through `ref q = s.wv().b`, where `S` has a field
`b` too. -/
private def storeThroughPart : List String := [
  "struct W(Copyable, Movable):",
  "    var id: Int",
  "    def __init__(out self, id: Int):",
  "        self.id = id",
  "    def __deinit__(deinit self):",
  "        print(\"del\", self.id)",
  "struct V(Movable):",
  "    var b: W",
  "    def __init__(out self):",
  "        self.b = W(10)",
  "struct S(Movable):",
  "    var b: W",
  "    var v: V",
  "    def __init__(out self):",
  "        self.b = W(1)",
  "        self.v = V()",
  "    def wv(ref self) -> ref [self] V:",
  "        return self.v",
  "def main():",
  "    var s = S()",
  "    ref q = s.wv().b",
  "    q = s.v.b.copy()",
  "    print(\"end\", s.b.id, s.v.b.id)"]

-- The copy is made before the old value dies, as the compiler prints.
#guard runLines storeThroughPart == some (.finished ["del 10", "end 1 10", "del 1", "del 10"])

/-- `s.ws[0] = mk(s.inner().z)`, where `inner` returns `ref [self] V`. -/
private def builtFromPart : List String := [
  "struct W(Copyable, Movable):",
  "    var id: Int",
  "    def __init__(out self, id: Int):",
  "        self.id = id",
  "    def __deinit__(deinit self):",
  "        print(\"del\", self.id)",
  "def mk(w: W) -> W:",
  "    print(\"mk\", w.id)",
  "    return W(w.id + 100)",
  "struct V(Movable):",
  "    var z: W",
  "    def __init__(out self):",
  "        self.z = W(10)",
  "struct S(Movable):",
  "    var ws: List[W]",
  "    var z: W",
  "    var v: V",
  "    def __init__(out self):",
  "        self.ws = [W(1)]",
  "        self.z = W(2)",
  "        self.v = V()",
  "    def inner(ref self) -> ref [self] V:",
  "        return self.v",
  "def main():",
  "    var s = S()",
  "    s.ws[0] = mk(s.inner().z)",
  "    print(\"end\", s.ws[0].id)"]

-- The new element would be built in place in what `mk` reads.
#guard runLines builtFromPart matches some (.rejected ⟨"main", .argumentExclusivity _⟩)

end MojoGrimoireTest.Elab.WholeOrigin
