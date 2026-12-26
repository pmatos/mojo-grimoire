import MojoGrimoire.Core.Types
import MojoGrimoire.Core.Keywords

/-!
The text of the asserts of `std.testing` (#1824), in the language itself.

They are written as the functions of the prelude are (`functionSource`): `F`
stands for the name of the function and `T` for the type of its first
argument. An assert that does not hold raises an error. The text of that
error starts with the place of the call. The name of the file is not known, so `?` stands
for it, and for all of the place in a call that has none (`placeOf`). A call with
`location=` has that place last among its arguments.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- An expression for the text of the place in an error: the one that `location=` gives, or
that of the call, for which `own` is an expression. -/
def spotText (own : String) : String := "(String(location.value()) if location else " ++ own ++ ")"

/-- An assert with the parameters `ps`, which holds when `test` does. `text` makes the text
of its error, `text`, from the variable `start`, which has the place: `place`, or what the
last parameter gives, whose type is named `spot`, if there is one (`spotText`). -/
def assertText (place : String) (spot : Option Name) (ps test text : String) : String :=
  let start := match spot with
    | none => "\"At " ++ place ++ ": AssertionError: \""
    | some _ => "\"At \", " ++ spotText ("String(\"" ++ place ++ "\")") ++ ", \": AssertionError: \""
  "def F(" ++ ps ++ ((spot.map (", location: " ++ ·)).getD "") ++ ") raises:\n    if " ++ test ++
  ":\n        return\n    var start = String(" ++ start ++ ")\n" ++ text ++ "    raise Error(text)\n"

/-- The parameters `ps` of an assert, with a message after them when
`message` holds. -/
def assertParams (ps : String) (message : Bool) : String := if message then ps ++ ", msg: String" else ps

/-- `assert_equal`, or `assert_not_equal` when `differ` holds: two values,
compared once. A message that is not empty comes last in the error. -/
def assertEqualSource (place : String) (spot : Option Name) (differ message : Bool) : String :=
  let (test, sign) := if differ then ("not (lhs == rhs)", "!=") else ("lhs == rhs", "==")
  assertText place spot (assertParams "lhs: T, rhs: T" message) test <|
    "    var text = String(start, \"`left " ++ sign ++
    " right` comparison failed:\\n   left: \", String(lhs), \"\\n  right: \", String(rhs))\n" ++
    (if message then "    if msg != \"\":\n        text = String(text, \"\\n  reason: \", msg)\n" else "")

/-- `assert_true`, or `assert_false` when `negated` holds: the truth of a
value. -/
def assertTrueSource (place : String) (spot : Option Name) (negated message : Bool) : String :=
  let (test, found) := if negated then ("not val", "True") else ("val", "False")
  assertText place spot (assertParams "val: T" message) test <|
    "    var text = String(start, " ++ (if message then "msg" else "\"condition was unexpectedly " ++ found ++ "\"") ++ ")\n"

/-- `assert_almost_equal`: two numbers that are close, as `isclose`, named
`Close`, says. -/
def assertCloseSource (place : String) (spot : Option Name) : String :=
  assertText place spot "lhs: T, rhs: T, msg: String, rtol: Float64, atol: Float64, equal_nan: Bool"
    "Close(lhs, rhs, rtol, atol, equal_nan)" "    var gap = lhs - rhs
    if gap < 0:
        gap = 0 - gap
    var text = String(start, lhs, \" is not close to \", rhs, \" with a diff of \", gap)
    if msg != \"\":
        text = String(text, \" (\", msg, \")\")
"

/-- The text of the assert `g`, whose name may hold the place of its call, for arguments of
the types `ts`, if `g` is one. A name that ends in `spotMark` has the argument of
`location=` last. -/
def assertSource (g : Name) (ts : List Ty) : Option String :=
  let given := g.endsWith spotMark
  let (place, g) := placeOf g
  let n := ts.length - if given then 1 else 0
  let spot := if given then some s!"T{n}" else none
  match g with
  | "assert_equal" | "assert_not_equal" => some (assertEqualSource place spot (g == "assert_not_equal") (n == 3))
  | "assert_true" | "assert_false" => some (assertTrueSource place spot (g == "assert_false") (n == 2))
  | "assert_almost_equal" => some (assertCloseSource place spot)
  | _ => none

end MojoGrimoire.Parse
