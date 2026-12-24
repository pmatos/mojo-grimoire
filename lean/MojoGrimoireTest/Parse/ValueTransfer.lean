import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the transfer mark `^` after a value (#2056): after parentheses, a
call, an operator, a literal and a constant. Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/writing/value_transfers.cases.json`
records it.
-/

namespace MojoGrimoireTest.Parse.ValueTransfer

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations every program starts with. -/
private def decls : List String := [
  "@fieldwise_init",
  "struct D(Movable, Writable):",
  "    var n: Int",
  "    def __add__(self, o: D) -> D:",
  "        return D(self.n + o.n)",
  "    def __del__(deinit self):",
  "        print(\"del\", self.n)",
  "def f(n: Int) -> D:",
  "    return D(n)",
  "def r(ref a: D) -> ref[a] D:",
  "    return a"]

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls.map ("    " ++ ·)))).toOption.map
    (run · 100000)

/-- The rejection of `main` with the error `e`. -/
private def rejects (e : CheckError) : Option Outcome := some (.rejected ⟨"main", e⟩)

/-- Whether `main` is rejected as a transfer out of a constant. -/
private def constant (ls : List String) : Bool :=
  inMain ls matches some (.rejected ⟨"main", .transferFromConstant ..⟩)

/-- Whether `main` is rejected as a transfer out of a place without an origin. -/
private def element (ls : List String) : Bool :=
  inMain ls matches some (.rejected ⟨"main", .transferFromElement ..⟩)

-- `(a)^` is `a^`.
#guard inMain ["var a = D(1)", "var b = ((a))^", "print(b)"] ==
  some (.finished ["D(n=1)", "del 1"])
#guard inMain ["var a = D(1)", "var b = (a)^", "print(a)"] == rejects (.uninitializedUse (.var "a"))

-- After a call, an operator or a tuple the mark changes nothing.
#guard inMain ["print(f(1)^)", "print(2)"] == some (.finished ["D(n=1)", "del 1", "2"])
#guard inMain ["var a = D(1)", "print((a + a)^, 2)"] ==
  some (.finished ["del 1", "D(n=2) 2", "del 2"])
#guard inMain ["print(D(4)^.n)"] == some (.finished ["4", "del 4"])
#guard inMain ["var x = 3", "print((x + 1)^, (x < 4)^)", "print((1, 2)^)"] ==
  some (.finished ["4 True", "(1, 2)"])

-- A constant has no place to take the value from.
#guard constant ["print(((3))^)"]
#guard constant ["print(\"a\"^)"]
#guard constant ["print((1 + 2)^)"]
#guard constant ["print((not True)^)"]

-- Neither has a literal of a list or a dictionary, or what a call refers to.
#guard element ["print([1]^)"]
#guard element ["print({1: 2}^)"]
#guard element ["var a = D(1)", "var b = r(a)^", "print(b)"]

end MojoGrimoireTest.Parse.ValueTransfer
