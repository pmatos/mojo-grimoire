import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of members with no type before them, beside operators, in calls and in
constants (#1810). Each expected outcome is the compiler's (the pinned
nightly); `tests/sweep/member-types/` records many more.
-/

namespace MojoGrimoireTest.Parse.MemberOperands

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program of the struct `Q` with the `methods`, the declarations `decls`, and a `main` whose body
is `body`. -/
private def program (methods decls body : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (["@fieldwise_init", "struct Q(ImplicitlyCopyable):", "    var n: Int",
    "    comptime A = Q(5)"] ++ methods.map ("    " ++ ·) ++ decls ++ "def main():" :: body.map ("    " ++ ·)))

/-- What the program does when it is accepted. -/
private def runMain (body : List String) (methods decls : List String := []) : Option Outcome :=
  match program methods decls body with
  | .ok prog => if (checkProgram prog).isOk then some (run prog 100000) else none
  | .error _ => none

/-- The error that rejects the program. -/
private def rejection (body : List String) (methods decls : List String := []) : Option CheckError :=
  match program methods decls body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error (.rejected r) => some r.error
  | .error _ => none

private def add := "def __add__(self, n: Int) -> Int: return n"
private def radd := "def __radd__(self, n: UInt8) -> Int: return 9"

-- An operator expects the type of its method's parameter.
#guard runMain ["print(Q(1) + .MIN, .MAX + Q(1))"] [add, radd] == some (.finished ["-9223372036854775808 9"])
#guard rejection ["print(Q(1) + .A)"] [add] matches some (.unknownAttribute ..)
#guard rejection ["print(.MAX + Q(1))"] [add] matches some .caseWithoutType
#guard rejection ["print(Q(1) + .MAX)"] [radd] matches some (.missingMethod ..)
#guard rejection ["print(Q(1) + .MAX)"] [add, "def __add__(self, o: Self) -> Int: return 1"] matches
  some (.ambiguousCall ..)

-- An assignment by an operator, and a chain.
#guard runMain ["var x: UInt8 = 1", "x -= .MAX", "print(x, .MIN < x < .MAX)"] == some (.finished ["2 True"])

-- Another argument decides the type, or the function.
#guard runMain ["print(max(1, .MAX), min(.MIN, UInt8(3)))"] == some (.finished ["9223372036854775807 0"])
#guard runMain ["f(1, .MAX)"] [] ["def f(x: Int, y: Int): print(1)", "def f(x: UInt8, y: Int): print(2)"] ==
  some (.finished ["1"])
#guard rejection ["f(.MAX)"] [] ["def f(x: Int): pass", "def f(x: UInt8): pass"] matches some (.ambiguousCall ..)

-- Constants and default values.
#guard runMain ["comptime x: Tuple[Int, UInt8] = (3, .MAX)", "print(x[1], f())"] []
  ["def f(q: Q = .A) -> Int: return q.n"] == some (.finished ["255 5"])
#guard rejection ["comptime x = .MAX"] matches some .caseWithoutType

-- `Bool` has members, but as a pattern only its cases.
#guard runMain ["var b: Bool = .MAX", "print(b, Bool.MIN)"] == some (.finished ["True False"])
#guard rejection ["match True:", "    case .MAX: pass", "    case _: pass"] matches some (.unknownAttribute ..)

end MojoGrimoireTest.Parse.MemberOperands
