import MojoGrimoire.Core.Types

/-!
The text of the asserts of `std.testing` (#1824), in the language itself.

They are written as the functions of the prelude are (`functionSource`): `F`
stands for the name of the function and `T` for the type of its first
argument. An assert that does not hold raises an error. The text of that
error starts with the place of the call, for which `?` stands here.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The parameters `ps` of an assert, with a message after them when
`message` holds. -/
def assertParams (ps : String) (message : Bool) : String := if message then ps ++ ", msg: String" else ps

/-- `assert_equal`, or `assert_not_equal` when `differ` holds: two values,
compared once. A message that is not empty comes last in the error. -/
def assertEqualSource (differ message : Bool) : String :=
  let (test, sign) := if differ then ("not (lhs == rhs)", "!=") else ("lhs == rhs", "==")
  "def F(" ++ assertParams "lhs: T, rhs: T" message ++ ") raises:\n    if " ++ test ++
  ":\n        return\n    var text = String(\"At ?: AssertionError: `left " ++ sign ++
  " right` comparison failed:\\n   left: \", String(lhs), \"\\n  right: \", String(rhs))\n" ++
  (if message then "    if msg != \"\":\n        text = String(text, \"\\n  reason: \", msg)\n" else "") ++
  "    raise Error(text)\n"

/-- `assert_true`, or `assert_false` when `negated` holds: the truth of a
value. -/
def assertTrueSource (negated message : Bool) : String :=
  let (test, found) := if negated then ("not val", "True") else ("val", "False")
  "def F(" ++ assertParams "val: T" message ++ ") raises:\n    if " ++ test ++
  ":\n        return\n    raise Error(String(\"At ?: AssertionError: \", " ++
  (if message then "msg" else "\"condition was unexpectedly " ++ found ++ "\"") ++ "))\n"

/-- `assert_almost_equal`: two numbers that are close, as `isclose`, named
`Close`, says. -/
def assertCloseSource : String := "
def F(lhs: T, rhs: T, msg: String, rtol: Float64, atol: Float64, equal_nan: Bool) raises:
    if Close(lhs, rhs, rtol, atol, equal_nan):
        return
    var gap = lhs - rhs
    if gap < 0:
        gap = 0 - gap
    var text = String(\"At ?: AssertionError: \", lhs, \" is not close to \", rhs, \" with a diff of \", gap)
    if msg != \"\":
        text = String(text, \" (\", msg, \")\")
    raise Error(text)
"

/-- The text of the assert `g` for arguments of the types `ts`, if `g` is
one. -/
def assertSource (g : Name) (ts : List Ty) : Option String :=
  match g with
  | "assert_equal" | "assert_not_equal" => some (assertEqualSource (g == "assert_not_equal") (ts.length == 3))
  | "assert_true" | "assert_false" => some (assertTrueSource (g == "assert_false") (ts.length == 2))
  | "assert_almost_equal" => some (assertCloseSource)
  | _ => none

end MojoGrimoire.Parse
