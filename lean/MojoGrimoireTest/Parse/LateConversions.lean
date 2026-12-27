import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of when the index of a subscript is converted (#1582).
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/operand-order/converted` records it.
-/

namespace MojoGrimoireTest.Parse.LateConversions

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- The struct `U` has a conversion from `Int`, and prints when a value of it is made and dies.
The getter and the setter of `RV`, `RB` and `BV` take one, by `ref`, as `var` or by value, and `GO` has only a getter. -/
private def lib : List String := [
  "struct U(ImplicitlyCopyable):",
  "    var n: Int",
  "    @implicit",
  "    def __init__(out self, n: Int):",
  "        print(\"new\", n); self.n = n",
  "    def __init__(out self, *, copy: Self):",
  "        print(\"copy\", copy.n); self.n = copy.n + 100",
  "    def __deinit__(deinit self): print(\"del\", self.n)",
  "struct RV:",
  "    var n: Int",
  "    def __init__(out self): self.n = 0",
  "    def __getitem__(self, ref k: U) -> Int: print(\"get\", k.n); return 1",
  "    def __setitem__(mut self, var k: U, v: Int): print(\"set\", k.n); self.n += v",
  "struct RB:",
  "    var n: Int",
  "    def __init__(out self): self.n = 0",
  "    def __getitem__(self, ref k: U) -> Int: print(\"get\", k.n); return 1",
  "    def __setitem__(mut self, k: U, v: Int): print(\"set\", k.n); self.n += v",
  "struct BV:",
  "    var n: Int",
  "    def __init__(out self): self.n = 0",
  "    def __getitem__(self, k: U) -> Int: print(\"get\", k.n); return 1",
  "    def __setitem__(mut self, var k: U, v: Int): print(\"set\", k.n); self.n += v",
  "struct GO:",
  "    var n: Int",
  "    def __init__(out self): self.n = 0",
  "    def __getitem__(self, k: U) -> Int: print(\"get\", k.n); return 1",
  "def five() -> Int: print(\"five\"); return 5",
  "def two(a: Int, b: Int): print(\"two\", a, b)",
  "def mm(mut a: Int, b: Int): print(\"mm\", a, b); a = 8",
  "def inc(mut i: Int) -> Int: i += 1; return i"]

/-- What `main` prints for the lines `body`. -/
private def outcome (body : List String) : Option (List String) :=
  match parseSubset ("\n".intercalate (lib ++ ["def main():"] ++ body.map ("    " ++ ·))) with
  | .ok prog => match run prog 1000000 with
    | .finished ls => some ls
    | _ => none
  | .error _ => none

-- A getter that takes the index by value converts it when it runs, and the setter converts it again.
#guard outcome ["var d = BV()", "print(d[1] + five())"] == some ["five", "new 1", "get 1", "del 1", "6"]
#guard outcome ["var d = BV()", "mm(d[1], five())"] ==
  some ["five", "new 1", "get 1", "del 1", "mm 1 5", "new 1", "set 1", "del 1"]
#guard outcome ["var d = BV()", "d[1] += five()"] ==
  some ["five", "new 1", "get 1", "del 1", "new 1", "set 1", "del 1"]
#guard outcome ["var d = BV()", "d[1] = five()"] == some ["five", "new 1", "set 1", "del 1"]
#guard outcome ["var d = BV()", "d[d[3]] += five()"] ==
  some ["five", "new 3", "get 3", "del 3", "new 1", "get 1", "del 1", "new 3", "get 3", "del 3", "new 1", "set 1", "del 1"]

-- An index that a getter takes by `ref` is converted in its turn, and kept until the setter has run.
#guard outcome ["var d = RV()", "print(d[1] + five())"] == some ["new 1", "five", "get 1", "del 1", "6"]
#guard outcome ["var d = RV()", "mm(d[1], five())"] == some ["new 1", "five", "get 1", "mm 1 5", "set 1", "del 1"]
#guard outcome ["var d = RV()", "d[1] += five()"] == some ["new 1", "five", "get 1", "set 1", "del 1"]
#guard outcome ["var d = RV()", "d[1] = five()"] == some ["new 1", "five", "set 1", "del 1"]

-- So is an index that is written as a `U`.
#guard outcome ["var d = BV()", "print(d[U(1)] + five())"] == some ["new 1", "five", "get 1", "del 1", "6"]
#guard outcome ["var d = BV()", "mm(d[U(1)], five())"] == some ["new 1", "five", "get 1", "mm 1 5", "set 1", "del 1"]

-- With no setter, the getter runs in its turn.
#guard outcome ["var d = GO()", "print(d[1] + five())"] == some ["new 1", "get 1", "del 1", "five", "6"]

end MojoGrimoireTest.Parse.LateConversions
