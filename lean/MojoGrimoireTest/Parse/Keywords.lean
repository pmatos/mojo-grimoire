import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of arguments given by keyword and of the markers `*` and `/` (#1740).
The rule is checked by the probes of `tests/sweep/keywords/`; these are the
errors that the text alone gives, which a probe cannot record, and one test
of each part of the rule. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.Keywords

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Runs `main` with the lines `body` after the declarations `decls`; a
syntax error gives `none`. -/
private def runWith (decls body : List String) : Option Outcome :=
  match parse ("\n".intercalate (decls ++ ["def main():"] ++ body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The text that `main` with the lines `body` prints, when it finishes. -/
private def textOf (body : List String) : Option (List String) :=
  match parse ("\n".intercalate ("def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => match runText prog 100000 with
    | .finished out => some out
    | _ => none
  | .error _ => none

-- The last line ends only when a `print` ends it.
#guard textOf ["print(1)", "print(2, end=\"\")"] == some ["1\n2"]
#guard textOf ["print(1)", "print(2)"] == some ["1\n2\n"]
#guard textOf ["print(\"\", end=\"\")"] == some [""]

/-- `f(a, b)`, which prints both. -/
private def f : List String := ["def f(a: Int, b: Int):", "    print(a, b)"]

/-- Whether the call `c` of `f` is a syntax error. -/
private def badCall (c : String) : Bool := runWith f [c] == none

-- The arguments of a call.
#guard badCall "f(a=1, 2)"
#guard badCall "f(a=1, a=2)"
#guard badCall "f(c=1, c=2)"
#guard badCall "f((a)=1)"
#guard badCall "f(p.x=1)"
#guard badCall "f(1=1)"
#guard badCall "f(True=1)"
#guard badCall "f(if=1, b=2)"
#guard badCall "f(var=1, b=2)"
#guard badCall "f(ref=1, b=2)"
#guard badCall "f(a=, b=2)"
#guard badCall "f(*, a=1)"

/-- Whether the subscript `s[i]` is a syntax error. -/
private def badIndex (i : String) : Bool := runWith [] ["var s = 1", s!"print(s[{i}])"] == none

-- The indices of a subscript, where a positional one may follow a keyword.
#guard badIndex "i=1, i=2"
#guard badIndex "i="
#guard !badIndex "i=1, 2"
#guard !badIndex "i=1,"
#guard !badIndex "1,"

/-- Whether the function `def g(ps)` is a syntax error. -/
private def badParams (ps : String) : Bool :=
  runWith [s!"def g({ps}):", "    pass"] ["pass"] == none

-- The markers.
#guard badParams "a: Int, *"
#guard badParams "/, a: Int"
#guard badParams "a: Int, *, b: Int, /"
#guard badParams "a: Int, *, b: Int, *, c: Int"
#guard badParams "a: Int, /, b: Int, /"
#guard badParams "a: Int = 1, b: Int"
#guard !badParams "a: Int, /, b: Int, *, c: Int"
#guard !badParams "a: Int = 1, *, b: Int"

/-- Whether the call `c` of `f` is rejected with the error `e`. -/
private def rejects (c : String) (e : CheckError → Bool) : Bool :=
  match runWith f [c] with
  | some (.rejected ⟨"main", err⟩) => e err
  | _ => false

-- Binding.
#guard runWith f ["f(b=1, a=2)", "f(3, b=4)"] == some (.finished ["2 1", "3 4"])
#guard rejects "f(1, c=2)" (· matches .arityMismatch ..)
#guard rejects "f(1, 2, 3)" (· matches .arityMismatch ..)
#guard rejects "f(1, 2, c=3)" (· == .unexpectedKeyword "c")
#guard rejects "f(1, 2, a=3)" (· == .unexpectedKeyword "a")
#guard rejects "f(b=x, a=y)" (· == .unknownVariable "x")
#guard rejects "f(b=True, a=y)" (· == .unknownVariable "y")

/-- `n(k)`, which prints `k` and gives it back. -/
private def n : List String := ["def n(k: Int) -> Int:", "    print(\"n\", k)", "    return k"]

-- The calls run in the order of the text.
#guard runWith (f ++ n) ["f(b=n(1), a=n(2))"] == some (.finished ["n 1", "n 2", "2 1"])

/-- Overloads that only the name of the argument tells apart. -/
private def g : List String :=
  ["def g(*, a: Int):", "    print(\"a\", a)", "def g(*, b: Int):", "    print(\"b\", b)"]

#guard runWith g ["g(b=1)", "g(a=2)"] == some (.finished ["b 1", "a 2"])
#guard runWith g ["g(1)"] matches some (.rejected ⟨"main", .noMatchingInit ..⟩)

end MojoGrimoireTest.Parse.Keywords
