import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the defaults of `Writable` and `Hashable` beside a struct's own
method that does not fit (#2056), and of the method that a temporary calls.
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/{writing,hashers}/beside_default.cases.json` and
`tests/sweep/members-places/receivers.cases.json` record it.
-/

namespace MojoGrimoireTest.Parse.SuppliedDefaults

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Runs a program of the struct `A` of one `Int`, which conforms to `traits` and
has the methods `ms`, and a `main` whose body is `body`. -/
private def go (traits : String) (ms body : List String) (main := "def main():") : Option Outcome :=
  let lines := ["from std.hash import Hasher, DefaultHasher", "@fieldwise_init", s!"struct A({traits}):", "    var n: Int"] ++
    ms.map ("    " ++ ·) ++ main :: body.map ("    " ++ ·)
  (parse ("\n".intercalate lines)).toOption.map (run · 100000)

/-- Whether `main` has a call that two methods fit. -/
private def ambiguous (o : Option Outcome) : Bool := o matches some (.rejected ⟨"main", .ambiguousCall ..⟩)

/-- Writes an `A` by a direct call, and by `print`. -/
private def written : List String := ["var s = String()", "A(1).write_to(s)", "print(s, A(1))"]

-- One that raises is never called; one with another parameter is chosen by it.
#guard go "Writable" ["def write_to(self, mut w: Some[Writer]) raises: w.write(\"own\")"] written ==
  some (.finished ["A(n=1) A(n=1)"])
#guard go "Writable" ["def write_to(self, mut w: Some[Writer], k: Int): w.write(\"own\", k)"]
    ["var s = String()", "A(1).write_to(s)", "A(1).write_to(s, 3)", "print(s)"] ==
  some (.finished ["A(n=1)own3"])
#guard go "Writable" ["def write_to(self, mut w: String): w.write(\"own\")"] written ==
  some (.finished ["own A(n=1)"])

-- Two own methods, of which one fits, need no default.
#guard go "Writable" ["def write_to(self, mut w: String): w.write(\"s\")",
    "def write_to(self, mut w: Some[Writer]): w.write(\"g\")"] written == some (.finished ["s g"])

-- Another result, `mut self` or a parameter with a default value does not decide.
#guard ambiguous (go "Writable" ["def write_to(self, mut w: Some[Writer]) -> Int: return 1"] written)
#guard ambiguous (go "Writable" ["def write_to(self, mut w: Some[Writer], k: Int = 1): pass"] written)
#guard ambiguous (go "Writable" ["def write_to(mut self, mut w: Some[Writer]): pass"]
  ["var a = A(1)", "var s = String()", "a.write_to(s)"])
#guard go "Writable" ["def write_to(mut self, mut w: Some[Writer]): pass"] written ==
  some (.finished ["A(n=1) A(n=1)"])

-- `write_repr_to` likewise.
#guard go "Writable" ["def write_repr_to(self, mut w: Some[Writer], k: Int): w.write(\"own\", k)"]
    ["var s = String()", "A(1).write_repr_to(s)", "A(1).write_repr_to(s, 3)", "print(s, repr(A(1)))"] ==
  some (.finished ["A(n=Int(1))own3 A(n=Int(1))"])

-- No field may have the name of a default.
#guard (parse "struct B(Writable):\n    var write_repr_to: Int\n    def __init__(out self):\n        self.write_repr_to = 1\ndef main():\n    print(1)").toOption.map
  (run · 1000) == some (.rejected ⟨"B", .duplicate "write_repr_to"⟩)

-- `hash` runs the default when no own `__hash__` fits.
#guard go "Hashable" ["def __hash__(self) -> Int: return 7"] ["print(A(1).__hash__(), hash(A(1)) == hash(1))"] ==
  some (.finished ["7 True"])
#guard go "Hashable" ["def __hash__(self, mut h: Some[Hasher]) raises: pass"]
    ["var h = DefaultHasher()", "A(1).__hash__(h)", "print(h.finish() == hash(1))"] == some (.finished ["True"])
#guard go "Hashable" ["def __hash__(self) -> Int: return 7",
    "def __hash__(self, mut h: Some[Hasher]): (self.n + 1).__hash__(h)"]
    ["print(A(1).__hash__(), hash(A(1)) == hash(2))"] == some (.finished ["7 True"])
#guard ambiguous (go "Hashable" ["def __hash__(self, mut h: Some[Hasher]) -> Int: return 1"]
  ["var h = DefaultHasher()", "A(1).__hash__(h)"])

-- A temporary and `a^` call the method that takes `var self`.
private def two (first second : String) : List String :=
  [s!"def f({first}) -> Int: return 1", s!"def f({second}) -> Int: return 2"]
#guard go "Movable" (two "self" "var self") ["var a = A(1)", "print(A(1).f(), a.f())", "print(a^.f())"] ==
  some (.finished ["2 1", "2"])
#guard go "Movable" (two "mut self" "ref self") ["var a = A(1)", "print(A(1).f(), a.f())"] ==
  some (.finished ["2 1"])
#guard go "Movable" (two "self" "ref self") ["var a = A(1)", "print(A(1).f(), a.f())"] ==
  some (.finished ["1 1"])

end MojoGrimoireTest.Parse.SuppliedDefaults
