import MojoGrimoire.Core.Source
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a struct that dies whole before one of its parts is given a value (#1592,
`MojoGrimoire.Parse.withWholeDeaths`). Each expected outcome is the compiler's (the pinned nightly), as
`whole_deaths*.cases.json` in `tests/sweep/destruction` record it.
-/

namespace MojoGrimoireTest.Parse.WholeDeaths

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def decls : List String :=
  ["struct C(ImplicitlyCopyable):", "    var id: Int", "    def __init__(out self, id: Int):", "        self.id = id",
   "    def __deinit__(deinit self): print(\"drop\", self.id)",
   "def take(var c: C): print(\"take\", c.id)",
   "@fieldwise_init", "struct Duo(Movable):", "    var a: C", "    var b: C"]

private def outcome (body : List String) (pre : List String := []) : Option Outcome :=
  match parseSubset ("\n".intercalate (decls ++ pre ++ ["def main():"] ++ body.map ("    " ++ ·))) with
  | .ok p => some (run p 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

/-- Whether the program is one of source once it is read, so that its deaths are written as source writes them. -/
private def isSource (body : List String) : Bool :=
  match parseSubset ("\n".intercalate (decls ++ ["def main():"] ++ body.map ("    " ++ ·))) with
  | .ok p => (SourceProgram.ofCore? p).isSome
  | .error _ => false

private def prints (out body : List String) (pre : List String := []) : Bool := outcome body pre == some (.finished out)

private def splits (body : List String) : Bool :=
  match outcome body with
  | some (.rejected r) => (r.error matches .partiallyDestroyed _)
  | _ => false

private def duo : String := "var q = Duo(C(1), C(2))"

-- Nothing uses `q` after the store but the new part, so `q` dies whole before it, on both ways of an `if`.
#guard prints ["drop 1", "drop 2", "take 5", "drop 5", "x"] [duo, "q.a = C(5)", "take(q.a^)", "print(\"x\")"]
#guard prints ["drop 1", "drop 2", "take 5", "drop 5", "x"]
  [duo, "if q.a.id == 1:", "    q.a = C(5)", "    take(q.a^)", "print(\"x\")"]
#guard prints ["drop 1", "drop 2", "else", "x"]
  [duo, "if q.a.id == 2:", "    q.a = C(5)", "    take(q.a^)", "else:", "    print(\"else\")", "print(\"x\")"]
-- A part that is given back makes it whole again.
#guard prints ["drop 5", "drop 2", "m", "take 6", "drop 6", "x 1", "drop 1"]
  [duo, "var k = q.a^", "q.a = C(5)", "print(\"m\")", "q.a = C(6)", "take(q.a^)", "print(\"x\", k.id)"]
-- One that lacks a part cannot die.
#guard splits [duo, "var k = q.a^", "q.a = C(5)", "take(q.a^)", "print(\"x\", k.id)"]
#guard splits [duo, "var c = q^", "q.a = C(5)", "q.a = C(6)", "var k = q.a^", "q = Duo(C(8), C(9))", "print(c.a.id, k.id)"]
#guard splits ["var q: Duo", "q.a = C(5)", "q.a = C(6)", "take(q.a^)", "print(\"x\")"]
#guard isSource [duo, "q.a = C(5)", "take(q.a^)", "print(\"x\")"]
#guard isSource [duo, "var c = q^", "q.a = C(5)", "q.a = C(6)", "var k = q.a^", "q = Duo(C(8), C(9))", "print(c.a.id, k.id)"]
-- Where it cannot be reached there is no error.
#guard prints ["drop 1", "drop 2", "x"]
  [duo, "if False:", "    var c = q^", "    q.a = C(5)", "    q.a = C(6)", "    take(q.a^)", "print(\"x\")"]
-- A field of a `deinit` parameter is a value of its own.
#guard prints ["drop 1", "drop 2", "take 9", "drop 9", "tail 3", "drop 3"] ["var w = W(Duo(C(1), C(2)), C(3))", "w^.m()"]
  ["@fieldwise_init", "struct W(Movable):", "    var a: Duo", "    var b: C", "    def m(deinit self):",
   "        self.a.a = C(9)", "        take(self.a.a^)", "        print(\"tail\", self.b.id)"]

end MojoGrimoireTest.Parse.WholeDeaths
