import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the lists that a text is cut into, of the loops over the parts of a
text, and of `Codepoint` (#1820). Each verdict is the pinned compiler's for
the program.
-/

namespace MojoGrimoireTest.Parse.TextPieces

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body before : List String) (raises : Bool) : Option Outcome :=
  let main := if raises then "def main() raises:" else "def main():"
  match parseSubset ("\n".intercalate (before ++
    [main, "    var s: String = \" aé b,c \""] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) (raises := false) : Bool :=
  outcome body before raises == some (.finished out)

/-- Whether the program is rejected in `main` with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := []) : Bool :=
  match outcome body before false with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

private def counts := ["def f(l: List[StringSpan[_]]) -> Int:", "    return len(l)"]

-- The parts of a text.
#guard prints ["print(s.split(\",\"), s.split(\",\", 1), s.split())"]
  ["[ aé b, c ] [ aé b, c ] [aé, b,c]"]
#guard prints ["print(s.split(maxsplit=1), s.split(sep=None))"] ["[aé, b,c ] [aé, b,c]"]
#guard prints ["var t: String = \"x\\ny\\n\"", "print(t.splitlines())"] ["[x, y]"]
#guard prints ["print(f(s.split()), f(\"p q\".split()))"] ["2 2"] counts
#guard prints ["print(\"-\".join(s.split()), \"-\".join(\"p q\".split()))"] ["aé-b,c p-q"]
#guard rejects ["print(\"x\".splitlines())"] (· matches .unknownAttribute ..)

-- A change of the text ends the list, and what is taken from it.
#guard rejects ["var v = s.split()", "s += \"x\"", "print(v)"] (· matches .invalidatedReference ..)
#guard rejects ["var e = s.split()[0]", "s += \"x\"", "print(e)"] (· matches .invalidatedReference ..)
#guard rejects ["for x in s.split():", "    s += x"] (· matches .argumentExclusivity ..)
#guard rejects ["s = s.split()[0]"] (· matches .typeMismatch ..)
#guard rejects ["s = String(s.split()[0])"] (· matches .argumentExclusivity ..)

-- A view from a list of views is one of the same text.
#guard prints ["var e = s.split()[0]", "var v = s.split(\",\")", "v = e.split(\"a\")", "print(v)"]
  ["[, é]"]

-- Loops over the parts of a text.
#guard prints ["for c in s.strip():", "    print(c)"] ["a", "é", " ", "b", ",", "c"]
#guard prints ["for c in s.strip().codepoint_slices_reversed():", "    print(c)"]
  ["c", ",", "b", " ", "é", "a"]
#guard prints ["for c in \"aé\".codepoints():", "    print(c, Int(c))"] ["a 97", "é 233"]
#guard prints ["for b in s[byte=1:4].bytes():", "    print(b)"] ["97", "195", "169"]
#guard rejects ["for c in s.codepoints():", "    s += \"x\""] (· matches .invalidatedReference ..)
#guard rejects ["for var c in s:", "    s += \"x\"", "    print(c)"] (· matches .invalidatedReference ..)

-- `Codepoint`.
#guard prints ["var c = Codepoint(\"a\")", "print(c, Int(c), c == Codepoint.ord(\"a\"), c.is_ascii_digit())"]
  ["a 97 True False"]
#guard prints ["print(Codepoint(97), Codepoint(\"é\").to_u32())"] ["a 233"]

end MojoGrimoireTest.Parse.TextPieces
