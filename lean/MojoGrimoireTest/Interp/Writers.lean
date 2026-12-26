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
written, and `H` writes a `P` within its own text. `W` does the same with an
`L`, whose text has any length. -/
private def structs : List String :=
  ["struct Buf(Writer):", "    var s: String",
   "    def __init__(out self):", "        self.s = \"\"",
   "    def write_string(mut self, string: StringSpan):", "        self.s += \"|\"",
   "        self.s += string",
   "@fieldwise_init", "struct P(Writable, Copyable):", "    var n: Int",
   "    def write_to(self, mut w: Some[Writer]):", "        print(\"p\")", "        w.write(\"P\", self.n)",
   "@fieldwise_init", "struct H(Writable, Copyable):", "    var p: P",
   "    def write_to(self, mut w: Some[Writer]):", "        w.write(self.p)",
   "@fieldwise_init", "struct L(Writable, Copyable):", "    var n: Int",
   "    def write_to(self, mut w: Some[Writer]):", "        print(\"p\")", "        w.write_string(\"x\" * self.n)",
   "@fieldwise_init", "struct W(Writable, Copyable):", "    var l: L",
   "    def write_to(self, mut w: Some[Writer]):", "        w.write(self.l)",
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

-- 23 bytes decide whether a write within a write is counted again.
private def times (body : List String) : Option Nat := (shown body).map fun ls => (ls.filter (· == "p")).length
#guard times ["print(String(W(L(23))))"] == some 3
#guard times ["print(String(W(L(24))))"] == some 2
#guard times ["print(Error(W(L(23))))"] == some 3
#guard times ["print(Error(W(L(24))))"] == some 2
#guard times ["var s = String(\"0123456789\")", "s.write(W(L(13)), \"\")"] == some 3
#guard times ["var s = String(\"0123456789\")", "s.write(W(L(14)), \"\")"] == some 2
#guard times ["var s = String(\"0123456789\")", "s.write(W(L(40)))"] == some 2

-- `join` and `format`.
#guard times ["print(\",\".join([L(5)]))"] == some 2
#guard times ["print(\",\".join([L(11), L(11)]))"] == some 5
#guard times ["print(\",\".join([L(11), L(12)]))"] == some 4
#guard shown ["print(\"{}-{}\".format(P(1), P(2)))"] == some ["p", "p", "P1-P2"]
#guard shown ["print(\"{!r}\".format(P(1)))"] == some ["P(n=Int(1))"]
#guard shown ["print(\"{} {!r}\".format(D(1, True), [D(2, False)]))"] ==
  some ["D(a=1, b=True) Array[D, 1]([D(a=Int(2), b=False)])"]

-- The elements of a list are not counted again.
#guard times ["print(String([H(P(1))]))"] == some 2
#guard times ["print(String((H(P(1)), 2)))"] == some 3
#guard times ["print(repr([H(P(1))]))"] == some 0

-- A `print` holds up to 4096 bytes of its line, and a `write` on an output none.
private def long : List String :=
  ["@fieldwise_init", "struct M(Copyable, Writable):", "    var a: Int", "    var b: Int", "",
    "    def write_to(self, mut w: Some[Writer]):", "        w.write(String(\"a\") * self.a)", "        print(1)",
    "        w.write(String(\"b\") * self.b)", "        print(2)"]
private def letters (c : Char) (n : Nat) : String := "".pushn c n
#guard shown ["print(M(4000, 96))"] long == some ["1", "2", letters 'a' 4000 ++ letters 'b' 96]
#guard shown ["print(M(4000, 97))"] long == some ["1", letters 'a' 4000 ++ "2", letters 'b' 97]
#guard shown ["print(M(1, 4097), 3)"] long == some ["1", "a" ++ letters 'b' 4097 ++ "2", " 3"]
#guard shown ["print(M(4096, 0), end=\"\")"] long == some ["1", "2", letters 'a' 4096]
#guard shown ["var o = stdout", "o.write(M(1, 2), 3, \"\\n\")"] ("from std.sys import stdout" :: long) == some ["a1", "bb2", "3"]

-- The pieces of what `repr` gives.
private def reprPieces (e : String) : Option (List String) :=
  shown ["var b = Buf()", s!"var x = {e}", "x.write_repr_to(b)", "print(b.s)"]
#guard reprPieces "3" == some ["|Int|(||3|)"]
#guard reprPieces "D(1, True)" == some ["|D|(|a|=|Int|(||1|)|, |b|=|True|)"]
#guard reprPieces "String(\"a'\")" == some ["|'|a|\\'|'"]

-- A method of a value, and an element of a literal.
#guard shown ["print(String(\"ab\").byte_length(), [5, 6][1])"] == some ["2 6"]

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

-- `write_to` and `write_repr_to` by name, on values of the library (#975).
private def lists : List String := ["struct M(Movable):", "    var n: Int"]
#guard shown ["var s = String()", "var xs: List[Int] = [1, 2]", "xs.write_to(writer=s)", "xs[1:].write_to(s)",
    "var d: Dict[Int, Int] = {1: 2}", "d.write_to(writer=s)", "Optional(3).write_to(s)", "print(s)"] ==
  some ["[1, 2][2]{1: 2}3"]
#guard rejects ["var xs: List[Int] = [1]", "xs.write_to()"] (· matches .arityMismatch ..)
#guard rejects ["var s = String()", "(1, 2).write_repr_to(s, 1)"] (· matches .arityMismatch ..)
#guard rejects ["var n = 1", "var xs = List[M]()", "xs.write_to(n)"] (· matches .typeMismatch ..) lists
#guard rejects ["var s = String()", "var xs = List[M]()", "xs.write_repr_to(s)"] (· matches .violatedConstraint ..) lists
-- A writer needs a value.
#guard rejects ["var s: String", "s.write(1)"] (· matches .uninitializedUse _)
#guard rejects ["var s: String", "var n = 3", "n.write_to(s)"] (· matches .uninitializedUse _)

end MojoGrimoireTest.Interp.Writers
