import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Print.Source
import MojoGrimoire.Interp.Run

/-!
Tests of a `TrivialRegisterPassable` struct used by value, as an `Int` is
(#217): a transfer `p^` of it has no effect, and an argument or a receiver
passed `read` is a copy, so it never clashes with another argument. Each
result is the pinned compiler's (nightly 1.3.0.dev2026111905);
`tests/conformance/structs/trivial_*` and `tests/conformance/refs/trivial_*`
hold such programs. Each accepted program here is also rechecked through its
elaboration (`checkElaborated`). A `ref` bound to a call whose by-value
argument is destroyed before the call rechecks too
(`MojoGrimoireTest/Check/RefTargetDrops.lean`, #38).
-/

namespace MojoGrimoireTest.Check.TrivialByValue

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Print
  MojoGrimoire.Interp

private def trp : List String :=
  ["@fieldwise_init", "struct R(TrivialRegisterPassable):", "    var x: Int",
   "    def show(self, mut o: R):", "        o.x += 5", "        print(self.x, o.x)",
   "    def look(ref self, o: R):", "        print(self.x + o.x)",
   "    def bump(mut self):", "        self.x += 1"]

/-- The program of the declarations `trp` and the lines `ls`. -/
private def source (ls : List String) : String := "\n".intercalate (trp ++ ls)

/-- The rejection of the program, or `none` when the source check accepts
it and the explicit recheck of its elaboration accepts it too; a source
that the check accepts and the recheck rejects is `some ("recheck", e)`. -/
private def verdict (ls : List String) : Option (Name × CheckError) :=
  match parse (source ls) with
  | .error _ => some ("parse", .unknownVariable "")
  | .ok p => match SourceProgram.ofCore? p with
    | none => some ("source", .unknownVariable "")
    | some s => match checkSource s with
      | .error r => some (r.decl, r.error)
      | .ok ir => match checkElaborated ir with
        | .error r => some ("recheck", r.error)
        | .ok () => none

/-- What running the program prints, or `none` when it is rejected or ends
otherwise. -/
private def prints (ls : List String) : Option (List String) :=
  match parse (source ls) with
  | .ok p => match run p 100000 with
    | .finished out => some out
    | _ => none
  | .error _ => none

-- The parser records the conformance, and `byValueIn` reads it.
#guard match parseRaw (source []) with
  | .ok p => p.structs.map (fun sd => (sd.registerPassable, sd.copying == .implicit)) == [(true, true)] &&
      byValueIn p (.struct "R") && byValueIn p .int && !byValueIn p (.list (.struct "R"))
  | .error _ => false
#guard match parseRaw (source ["@fieldwise_init", "struct W(ImplicitlyCopyable):", "    var x: Int"]) with
  | .ok p => !byValueIn p (.struct "W")
  | .error _ => false
-- The printer writes it back.
#guard match parseRaw (source []) with
  | .ok p => p.roundTrips
  | .error _ => false

-- A transfer has no effect: `a` keeps its value, also before a method that
-- changes it.
#guard prints ["def main():", "    var a = R(1)", "    var b = a^", "    b.x = 2",
    "    print(a.x, b.x)"] == some ["1 2"]
#guard prints ["def main():", "    var a = R(1)", "    a^.bump()", "    print(a.x)"] == some ["2"]
#guard verdict ["def take(var r: R):", "    print(r.x)", "def main():", "    var a = R(1)",
    "    take(a^)", "    take(a^)", "    print(a.x)"] == none

-- A `read` argument is a copy: `f(a, a)` is accepted and the copy keeps
-- the value it had before the call.
#guard prints ["def f(mut r: R, s: R):", "    r.x += 10", "    print(r.x, s.x)", "def main():",
    "    var a = R(1)", "    f(a, a)", "    print(a.x)"] == some ["11 1", "11"]
#guard verdict ["def f(mut r: R, s: R):", "    r.x += 10", "def main():", "    var a = R(1)",
    "    f(a, a)"] == none
#guard verdict ["def inspect(ref a: R, b: R):", "    print(a.x + b.x)", "def main():",
    "    var r = R(1)", "    ref e = r", "    inspect(r, r)", "    inspect(e, r)"] == none
-- A `read` receiver is a copy too.
#guard prints ["def main():", "    var a = R(1)", "    a.show(a)", "    print(a.x)"] == some ["1 6", "6"]
#guard verdict ["def main():", "    var a = R(1)", "    a.look(a)"] == none
-- Two `mut` arguments still clash.
#guard verdict ["def both(mut a: R, mut b: R):", "    pass", "def main():", "    var r = R(1)",
    "    both(r, r)"] == some ("main", .argumentExclusivity (.var "r"))

end MojoGrimoireTest.Check.TrivialByValue
