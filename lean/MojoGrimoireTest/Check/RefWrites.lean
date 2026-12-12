import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Check.RefPassing

/-!
Writes through a reference to an `Int` or a `Bool` variable, and the
reference passed `mut`. The examples feed `resolvePlace_refVar`,
`changePlace_refVar`, `passedPlace_refVar`, `passedPlace_plainVar`,
`locationArgs_mutVar` and `checkExclusive_refVar_origin` the state that
`var x: Int = 1` and `ref r = x` leave, so that their premises are met. The
programs pin what the checker accepts and rejects. Their outputs and
rejections are the reference compiler's (1.3.0.dev2026111905). A program
rejected for a use with no value ends at that use, so that no later use
could be the one rejected.
-/

namespace MojoGrimoireTest.Check.RefWrites

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Check.RefFacts MojoGrimoire.Interp
  MojoGrimoire.Parse TypeCleanup

/-- The variable `x`, an owned `Int` that holds a value. -/
private def xVar : VarState := ⟨"x", .int, .owned, [], [], [[]], [], []⟩

/-- The variable `r`, bound with `ref` to `x`, which may be changed through. -/
private def rVar : VarState := ⟨"r", .int, .alias [.var "x"] true false false, [], [], [], [], []⟩

/-- The state after `var x: Int = 1` and `ref r = x`. -/
private def bound : State := { vars := [rVar, xVar], live := true, stale := [], changes := .empty, resolved := [] }

private theorem boundOrigins : VarOrigins bound.vars := by
  intro v mem os m sub tmp access o inOs
  simp only [bound, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [rVar, Access.alias.injEq] at access
    obtain ⟨rfl, -⟩ := access
    simp only [List.mem_singleton] at inOs
    exact ⟨"x", inOs⟩
  · simp [xVar] at access

/-- `r` may be `x` only. -/
example : resolvePlace bound.vars (.var "r") = [.var "x"] := resolvePlace_refVar rfl rfl

/-- A change of `r` is recorded on `x`, and invalidates nothing. -/
example (prog : Program) :
    (changePlace prog (.var "r")).run bound = .ok ((), { bound with changes := ChangeLog.empty.push ("x", []) }) :=
  changePlace_refVar prog rfl rfl boundOrigins

/-- `x` passed `mut`, as a location. -/
private def xPassed : PassedLoc :=
  { conv := .mutable, place := .var "x", places := [.var "x"], shapes := [some ("x", [])] }

/-- `r` passed `mut`, as a location. -/
private def rPassed : PassedLoc :=
  { conv := .mutable, place := .var "r", places := [.var "x"], shapes := [some ("x", [])] }

/-- `r`, passed `mut`, is passed as `x`, whole. -/
example (prog : Program) : (passedPlace prog .mutable (.var "r")).run bound = .ok (rPassed, bound) :=
  passedPlace_refVar prog .mutable rfl rfl

/-- `two(x, r)` passes `x` and `r` `mut`, as the locations `x` and `r`. -/
example (prog : Program) :
    (locationArgs prog [⟨.mutable, "a", .int⟩, ⟨.mutable, "b", .int⟩]
      [.place (.var "x"), .place (.var "r")]).run bound = .ok ([xPassed, rPassed], bound) := by
  rw [locationArgs_mutVar, bind_value (s := bound) (mid := bound) (by
    rw [locationArgs_mutVar, locationArgs_nil]
    simp only [pure_bind]
    rw [bind_value (passedPlace_refVar prog .mutable (s := bound) rfl rfl)]
    rfl)]
  rw [bind_value (passedPlace_plainVar prog .mutable (s := bound) (w := xVar) rfl (by simp [xVar]))]
  rfl

/-- Its exclusivity check rejects them. -/
example (s out : State) : (checkExclusive [xPassed, rPassed]).run s ≠ .ok ((), out) :=
  checkExclusive_refVar_origin (pre := [_]) (post := []) (sub := false) (List.mem_singleton.mpr rfl)

/-- The outcome of checking and running the source. -/
private def outcome (source : String) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · 1000)

/-- The class that the checker rejects the source with, if it parses and is
rejected. -/
private def rejection (source : String) : Option CheckError :=
  match outcome source with
  | some (.rejected r) => some r.error
  | _ => none

private def bumps : String :=
  "def bump(mut n: Int):\n    n += 1\n\n\ndef flip(mut n: Bool):\n    n = not n\n\n\n"

private def twos : String :=
  "def two(mut a: Int, mut b: Int):\n    a += b\n\n\n"

/-- A write through `r` changes `x`, and `q`, another reference to `x`,
stays valid. -/
private def writes : String :=
  "def main():\n    var x: Int = 1\n    ref r = x\n    ref q = x\n    r = 5\n    print(x, r, q)\n" ++
  "    var b: Bool = False\n    ref c = b\n    c = True\n    print(b, c)\n"

#guard outcome writes == some (.finished ["5 5 5", "True True"])

/-- `r` passed `mut` changes `x`, and `q` stays valid. -/
private def passes : String :=
  bumps ++ "def main():\n    var x: Int = 1\n    ref r = x\n    ref q = x\n    bump(r)\n" ++
  "    print(x, r, q)\n    var b: Bool = False\n    ref c = b\n    flip(c)\n    print(b, c)\n"

#guard outcome passes == some (.finished ["2 2 2", "True True"])

/-- `two(x, r)`, where `r` is bound to `x`. -/
private def originBeside : String :=
  twos ++ "def main():\n    var x: Int = 1\n    ref r = x\n    two(x, r)\n    print(x)\n"

#guard rejection originBeside matches some (.argumentExclusivity ..)

/-- `two(r, q)`, where both are bound to `x`. -/
private def twoRefs : String :=
  twos ++ "def main():\n    var x: Int = 1\n    ref r = x\n    ref q = r\n    two(r, q)\n    print(x)\n"

#guard rejection twoRefs matches some (.argumentExclusivity ..)

/-- `two(c, b)` on `Bool`s, where `c` is bound to `b`. -/
private def boolBeside : String :=
  "def two(mut a: Bool, mut b: Bool):\n    a = b\n\n\n" ++
  "def main():\n    var b: Bool = True\n    ref c = b\n    two(c, b)\n    print(b)\n"

#guard rejection boolBeside matches some (.argumentExclusivity ..)

/-- `two(r, y)`, where `r` is bound to `x`, another variable. -/
private def apart : String :=
  twos ++ "def main():\n    var x: Int = 1\n    var y: Int = 2\n    ref r = x\n    two(r, y)\n" ++
  "    print(x, y)\n"

#guard outcome apart == some (.finished ["3 2"])

/-- `x`, an `Int` passed `read`, is copied, so it may be passed beside `r`
passed `mut`. -/
private def readBeside : String :=
  "def one(mut a: Int, b: Int):\n    a += b\n\n\n" ++
  "def main():\n    var x: Int = 1\n    ref r = x\n    one(r, x)\n    print(x)\n"

#guard outcome readBeside == some (.finished ["2"])

/-- A reference to a `ref` parameter may not be changed through. -/
private def readOnlyWrite : String :=
  "def f(ref x: Int):\n    ref r = x\n    r = 5\n    print(r)\n\n\n" ++
  "def main():\n    var a: Int = 1\n    f(a)\n    print(a)\n"

#guard rejection readOnlyWrite matches some (.immutablePlace ..)

/-- Nor passed `mut`. -/
private def readOnlyPass : String :=
  bumps ++ "def f(ref x: Int):\n    ref r = x\n    bump(r)\n    print(r)\n\n\n" ++
  "def main():\n    var a: Int = 1\n    f(a)\n    print(a)\n"

#guard rejection readOnlyPass matches some (.immutablePlace ..)

/-- A reference to a `mut` parameter may be. -/
private def mutParam : String :=
  bumps ++ "def f(mut x: Int):\n    ref r = x\n    r = 5\n    bump(r)\n    print(r)\n\n\n" ++
  "def main():\n    var a: Int = 1\n    f(a)\n    print(a)\n"

#guard outcome mutParam == some (.finished ["6", "6"])

/-- A write through a reference to an `Int` with no value is rejected. -/
private def intUninitialized : String :=
  "def main():\n    var x: Int\n    ref r = x\n    r = 5\n"

#guard rejection intUninitialized matches some (.uninitializedUse ..)

/-- So is one to a `Bool`. -/
private def boolUninitialized : String :=
  "def main():\n    var b: Bool\n    ref c = b\n    c = True\n"

#guard rejection boolUninitialized matches some (.uninitializedUse ..)

/-- So is a reference to a variable with no value passed `mut`. -/
private def passUninitialized : String :=
  bumps ++ "def main():\n    var x: Int\n    ref r = x\n    bump(r)\n"

#guard rejection passUninitialized matches some (.uninitializedUse ..)

/-- The value of the write may not give the variable its first value. -/
private def valueInitializes : String :=
  "def set(mut n: Int) -> Int:\n    n = 7\n    return 1\n\n\n" ++
  "def main():\n    var x: Int\n    ref r = x\n    r = set(x)\n"

#guard rejection valueInitializes matches some (.uninitializedUse ..)

/-- The variable may be given a value after the reference is bound, and
then be written through it. -/
private def initializedLater : String :=
  "def main():\n    var x: Int\n    ref r = x\n    x = 3\n    r = 5\n    print(x, r)\n"

#guard outcome initializedLater == some (.finished ["5 5"])

end MojoGrimoireTest.Check.RefWrites
