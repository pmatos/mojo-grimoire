import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of expressions as targets (#1810). Each expected outcome is the
compiler's (the pinned nightly); `tests/sweep/expression-targets/` records many
more.
-/

namespace MojoGrimoireTest.Parse.WrongTargets

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `g` finds a place, and `v` makes a value, and
both say that they run. -/
private def pre : List String :=
  ["def g(ref x: Int) -> ref[x] Int:", "    print(\"g\")", "    return x",
   "def v(n: Int) -> Int:", "    print(\"v\")", "    return n"]

/-- The program of `pre` and a `main` whose body is `body`. -/
private def program (body : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·)))

/-- What the program of `body` does when it is accepted. -/
private def runMain (body : List String) : Option Outcome :=
  match program body with
  | .ok prog => if (checkProgram prog).isOk then some (run prog 100000) else none
  | .error _ => none

/-- The error that rejects the program of `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match program body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error (.rejected r) => some r.error
  | .error _ => none

-- A call finds its place before the value, and after it with `var`.
#guard runMain ["var n = 1", "g(n) = v(3)", "print(n)"] == some (.finished ["g", "v", "3"])
#guard runMain ["var n = 1", "var g(n) = v(3)", "print(n)"] == some (.finished ["v", "g", "3"])
#guard runMain ["var n = 1", "var (g(n), a) = (v(3), 4)", "print(n, a)"] ==
  some (.finished ["v", "g", "3 4"])

-- A type alone gives the names of a tuple their types.
#guard runMain ["var (a, b): Tuple[Int, Int]", "a = 1", "b = 2", "print(a, b)"] == some (.finished ["1 2"])
#guard rejection ["var (a, b): Int"] matches some (.typeMismatch ..)

-- An expression that finds no place is read as a value, then rejected.
#guard rejection ["1 = 2"] matches some (.immutablePlace ..)
#guard rejection ["var {x=a} = 3"] matches some (.unknownVariable "a")
#guard rejection ["var a = 0", "(a, 1) = (1, 2)"] matches some (.immutablePlace ..)
#guard rejection ["(_, 1) = (1, 2)"] matches some (.unknownVariable "_")
#guard rejection ["for (a, 1) in [(1, 2)]: pass"] matches some (.immutablePlace ..)

end MojoGrimoireTest.Parse.WrongTargets
