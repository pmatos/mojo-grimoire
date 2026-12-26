import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the sets, dictionaries and tuples that hold views of a text, of a
conditional expression of two views, and of variables of the types of literals
(#1820, #1946). Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.TextCollections

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (["def main() raises:", "    var s: String = \"b a b\"", "    var t: String = \"cd\""] ++
    body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

private def prints (body out : List String) : Bool := outcome body == some (.finished out)

/-- Whether the program is rejected in `main` with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) : Bool :=
  match outcome body with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

-- Sets and dictionaries of views end with the text that they show.
#guard prints ["var w = {x for x in s.split()}", "print(len(w), s.split()[0] in w)"] ["2 True"]
#guard prints ["var d = {s[byte=0:1]: 1}", "d[s[byte=2:3]] = 2", "print(d)"] ["{b: 1, a: 2}"]
#guard rejects ["var d = {s[byte=0:1]: 1}", "s += \"x\"", "print(len(d))"] (· matches .invalidatedReference ..)
#guard prints ["var d = {1: s[byte=0:1]}", "t += \"x\"", "print(d[1])"] ["b"]
#guard rejects ["var d = {s[byte=0:1]: 1}", "d[t[byte=0:1]] = 2"] (· matches .typeMismatch ..)

-- A view that may show either of two texts ends with both.
#guard prints ["var v = s[byte=0:1] if len(s.split()) > 2 else t[byte=0:1]", "print(v)"] ["b"]
#guard rejects ["var v = s[byte=0:1] if len(s.split()) > 2 else t[byte=0:1]", "t += \"x\"", "print(v)"]
  (· matches .invalidatedReference ..)

-- `in` asks the elements of a tuple that have the type of the value.
#guard prints ["print(s[byte=0:1] in (s[byte=2:3], 1), s[byte=0:1] in (1, s[byte=4:5]))"] ["False True"]

-- No value has the type of all literals.
#guard rejects ["var x: IntLiteral = 3"] (· matches .typeMismatch ..)
#guard rejects ["var x: StringLiteral[_] = \"a\""] (· matches .typeMismatch ..)
#guard rejects ["var x: IntLiteral"] (· matches .invalidType ..)
#guard rejects ["var x: IntLiteral = zz"] (· matches .unknownVariable ..)
#guard prints ["var x: FloatLiteral = 1", "print(x)"] ["1.0"]

end MojoGrimoireTest.Parse.TextCollections
