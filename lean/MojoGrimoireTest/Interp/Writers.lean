import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of writers (#2056): how often a value is written, the pieces that a
writer of the program is given, and what a function may do with `Some[Writer]`.
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/writers/` and `tests/sweep/writing/` record it.
-/

namespace MojoGrimoireTest.Interp.Writers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `Buf` keeps each piece that it is given between bars, `P` says when it is
written, and `H` writes a `P` within its own text. -/
private def structs : List String :=
  ["struct Buf(Writer):", "    var s: String",
   "    def __init__(out self):", "        self.s = \"\"",
   "    def write_string(mut self, string: StringSpan):", "        self.s += \"|\"",
   "        self.s += string",
   "@fieldwise_init", "struct P(Writable, Copyable):", "    var n: Int",
   "    def write_to(self, mut w: Some[Writer]):", "        print(\"p\")", "        w.write(\"P\", self.n)",
   "@fieldwise_init", "struct H(Writable, Copyable):", "    var p: P",
   "    def write_to(self, mut w: Some[Writer]):", "        w.write(self.p)",
   "@fieldwise_init", "struct D(Writable, Copyable):", "    var a: Int", "    var b: Bool"]

/-- How the program of `structs`, `decls` and a `main` of `body` ends. -/
private def outcome (decls body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (structs ++ decls ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- What a program prints that ends well. -/
private def shown (body : List String) (decls : List String := []) : Option (List String) :=
  if let some (.finished ls) := outcome decls body then some ls else none

/-- Whether the program is rejected with an error for which `p` holds. -/
private def rejects (body : List String) (p : CheckError → Bool) (decls : List String := []) : Bool :=
  if let some (.rejected r) := outcome decls body then p r.error else false

/-- The pieces that a `Buf` gets of the value whose text is `e`. -/
private def pieces (e : String) : Option (List String) :=
  shown ["var b = Buf()", s!"b.write({e})", "print(b.s)"]

-- The pieces of a value.
#guard pieces "\"ab\"" == some ["|ab"]
#guard pieces "True" == some ["|True"]
#guard pieces "-12" == some ["|-||12"]
#guard pieces "0" == some ["||0"]
#guard pieces "1.5" == some ["||1|.||5"]
#guard pieces "120.0" == some ["||1||2|0|.0"]
#guard pieces "List[Int]([1, 2])" == some ["|[||1|, ||2|]"]
#guard pieces "(1, \"x\")" == some ["|(|||1|, |x||)"]
#guard pieces "D(1, True)" == some ["|D|(|a|=||1|, |b|=|True|)"]

-- How often a value is written.
#guard shown ["print(P(1))"] == some ["p", "P1"]
#guard shown ["print(String(P(1)))"] == some ["p", "p", "P1"]
#guard shown ["var s = String()", "s.write(P(1))", "print(s)"] == some ["p", "P1"]
#guard shown ["var s = String()", "s.write(P(1), 2)", "print(s)"] == some ["p", "p", "P12"]
#guard shown ["var s = String()", "P(1).write_to(s)", "print(s)"] == some ["p", "P1"]
#guard shown ["print(String(H(P(1))))"] == some ["p", "p", "p", "P1"]
#guard shown ["var b = Buf()", "b.write(P(1), P(2))", "print(b.s)"] == some ["p", "p", "|P||1|P||2"]

-- A function that takes any writer.
private def helper : List String :=
  ["def twice(x: Int, mut w: Some[Writer]):", "    w.write(x)", "    w.write_string(\"!\")", "    x.write_to(w)"]
#guard shown ["var b = Buf()", "twice(3, b)", "var s = String()", "twice(3, s)", "print(b.s, s)"] helper ==
  some ["||3|!||3 3!3"]
#guard rejects ["twice(3, Buf())"] (· matches .immutablePlace ..) helper
#guard rejects ["var n = 1", "twice(3, n)"] (· matches .typeMismatch ..) helper
#guard rejects ["pass"] (· matches .missingMethod ..)
  ["def f(mut w: Some[Writer]):", "    w += \"a\""]
#guard rejects ["pass"] (· matches .notPrintable ..)
  ["def f(mut w: Some[Writer]):", "    print(w)"]
#guard rejects ["pass"] (· matches .traitConformance ..)
  ["struct Bad(Writer):", "    var n: Int"]

-- What a write asks for.
#guard rejects ["Buf().write(1)"] (· matches .immutablePlace ..)
#guard rejects ["var s = String()", "s.write(Buf())"] (· matches .noMatchingMethod _)
#guard rejects ["var b = Buf()", "b.write(Buf())"] (· matches .notPrintable ..)
#guard rejects ["var s = String()", "s.write(s)"] (· matches .argumentExclusivity ..)

end MojoGrimoireTest.Interp.Writers
