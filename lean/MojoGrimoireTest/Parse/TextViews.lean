import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the views of a text, `StringSpan`, and of `StaticString` (#1820).
Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.TextViews

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body before : List String) (raises : Bool) : Option Outcome :=
  let main := if raises then "def main() raises:" else "def main():"
  match parseSubset ("\n".intercalate (before ++
    [main, "    var s: String = \" aéb \""] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) (raises := false) : Bool :=
  outcome body before raises == some (.finished out)

/-- Whether the program is rejected in `main` with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := []) : Bool :=
  match outcome body before false with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

private def takesView := ["def f(v: StringSpan) -> Int:", "    return v.byte_length()"]
private def takesString := ["def f(v: String) -> Int:", "    return v.byte_length()"]

-- What gives a view.
#guard prints ["print(s.strip(), s[byte=1:4], s.removeprefix(\" a\"))"] ["aéb aé éb "]
#guard prints ["var v = s.as_bytes()", "print(len(v))", "print(v[1])", "print(v[2:4])"]
  ["6", "97", "[195, 169]"]
#guard prints ["print(String(unsafe_from_utf8=s.as_bytes()[1:2]))"] ["a"]

-- A view and a `String` in each other's place.
#guard prints ["print(f(s), f(s.strip()), f(\"ab\"))"] ["6 4 2"] takesView
#guard rejects ["print(f(s.strip()))"] (· matches .typeMismatch ..) takesString
#guard prints ["print(s.strip() == \"aéb\", s.strip() + \"!\", s + s.strip())"] ["True aéb!  aéb aéb"]

-- A change of the text ends its views.
#guard rejects ["var v = s.strip()", "s += \"c\"", "print(v)"] (· matches .invalidatedReference ..)
#guard rejects ["s += s.strip()"] (· matches .argumentExclusivity ..)

-- A text that is built where the one that is viewed stands.
#guard rejects ["s = String(s.strip())"] (· matches .argumentExclusivity ..)
#guard rejects ["s = s.strip() + s"] (· matches .argumentExclusivity ..)
#guard prints ["s = s + s.strip()", "print(s)"] [" aéb aéb"]
#guard prints ["s = String(String(s.strip()))", "print(s)"] ["aéb"]

-- A bound that cuts a character stops the run.
#guard outcome ["print(s[byte=0:3])"] [] false matches some (.failed .indexOutOfBounds _)

-- `StaticString`, a view of a literal.
#guard prints ["var t: StaticString = \"ab\"", "print(t, t.byte_length(), t + s, f(t))"]
  ["ab 2 ab aéb  2"] takesView
#guard rejects ["var t: StaticString = s", "print(t)"] (· matches .typeMismatch ..)

-- An element and a field that are texts.
#guard prints ["var l = [s, String(\"xyz\")]", "print(l[1][byte=1:], l[0].strip())"] ["yz aéb"]

end MojoGrimoireTest.Parse.TextViews
