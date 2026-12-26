import MojoGrimoire.Parse.Subset
import MojoGrimoire.Print.Source
import MojoGrimoire.Interp.Run

/-!
Tests of a field, an element or a method of a call that returns a reference,
`f(p).a` (#83). Each verdict and each printed line is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.RefCallPlaces

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def decls : List String :=
  ["@fieldwise_init", "struct I(Copyable, Movable):", "    var b: Int",
   "@fieldwise_init", "struct P(Movable):", "    var a: Int", "    var i: I", "    var l: List[Int]",
   "    def me(ref self) -> ref[self] Self:", "        return self",
   "    def bump(mut self):", "        self.a += 1",
   "def same(ref p: P) -> ref[p] P:", "    print(\"same\")", "    return p",
   "def ro(p: P) -> ref[p] P:", "    return p",
   "def arg(x: Int) -> Int:", "    print(\"arg\", x)", "    return x",
   "def consume(var xs: List[Int]) -> Int:", "    print(\"consume\")", "    return len(xs)",
   "def setit(mut p: P) -> Int:", "    p.a = 100", "    return 7",
   "def mm(mut a: Int, mut b: Int):", "    pass",
   "def mk() -> P:", "    return P(1, I(2), [3])",
   "@fieldwise_init", "struct S(Movable):", "    var n: Int",
   "    def __getitem__(self, i: Int) -> Int:", "        return self.n",
   "    def __setitem__(mut self, i: Int, v: Int):", "        print(\"set\", i, v)",
   "def change(mut i: Int, ref p: P) -> ref[p] P:", "    i += 1", "    return p",
   "def main():", "    var p = P(1, I(2), [4, 5])"]

private def source (body : List String) : String :=
  "\n".intercalate (decls ++ body.map ("    " ++ ·))

private def read (body : List String) : Except ReadError Program := parseSubset (source body)

private def prints (body : List String) (out : List String) : Bool :=
  (read body).toOption.map (run · 100000) == some (.finished out)

private def rejects (body : List String) (e : CheckError) : Bool :=
  (read body).toOption.map (run · 100000) == some (.rejected ⟨"main", e⟩)

private def outside (body : List String) : Bool := read body matches .error (.outside _)

#guard prints ["print(same(p).a, same(p).i.b)"] ["same", "same", "1 2"]
#guard prints ["print((same(p)).a)", "print(p.me().me().i.b)"] ["same", "1", "2"]
-- The call runs where the operand stands, and its field is read late.
#guard prints ["print(same(p).a, setit(p))"] ["same", "100 7"]
#guard prints ["print(same(p).a + setit(p))"] ["same", "107"]
#guard prints ["same(p).a = arg(5)", "print(p.a)"] ["same", "arg 5", "5"]
#guard prints ["same(p).a += setit(p)", "print(p.a)"] ["same", "107"]
#guard prints ["same(p).l[arg(0)] = arg(5)", "print(p.l[0])"] ["same", "arg 0", "arg 5", "5"]
#guard prints ["same(p).bump()", "same(p).l.append(3)", "same(p).i = I(8)", "p.me().a = 9",
  "print(p.a, p.i.b, len(p.l))"] ["same", "same", "same", "9 8 3"]
#guard prints ["ref r = same(p).a", "r = 4", "ref e = same(p).l[1]", "e = 41",
  "print(p.a, p.l[1])"] ["same", "same", "4 41"]
#guard prints ["_ = same(p).l", "same(p).a", "var y: Int = same(p).a", "print(y, len(same(p).l))"]
  ["same", "same", "same", "same", "1 2"]
#guard prints ["if same(p).a == 0:", "    print(\"n\")", "elif same(p).i.b == 2:", "    print(\"y\")"]
  ["same", "same", "y"]
private def rejectsImmutable (body : List String) : Bool :=
  (read body).toOption.any fun prog =>
    run prog 100000 matches .rejected ⟨"main", .immutablePlace _⟩

#guard rejectsImmutable ["ro(p).a = 3"]
#guard rejectsImmutable ["ro(p).bump()"]
#guard (read ["mm(same(p).a, p.a)"]).toOption.any fun prog =>
  run prog 100000 matches .rejected ⟨"main", .argumentExclusivity _⟩
#guard (read ["ref r = same(p).a", "var q = p^", "print(r)"]).toOption.any fun prog =>
  run prog 100000 matches .rejected ⟨"main", .uninitializedUse _⟩
#guard rejects ["print(same(p, 1).a)"] (.arityMismatch "same" 1 2)
-- A call that returns a value is held in a temporary whose members are
-- places (#1599).
#guard prints ["print(mk().a)"] ["1"]
#guard outside ["print(len(p.l).b)"]
-- An undeclared function is its own error before the access needs a
-- place, as in #1135 (#1595; probe error-order/deref_unknown_callee).
#guard rejects ["print(nope(p).a)"] (.unknownVariable "nope")
-- The second `pop` changes the list that the target's element is in.
#guard (read ["same(p).l[0] = same(p).l.pop()"]).toOption.any fun prog =>
  run prog 100000 matches .rejected ⟨"main", .argumentExclusivity _⟩
-- Each call runs at its operand, once per test and only on a taken path.
#guard prints ["print(arg(2), same(p).a)"] ["arg 2", "same", "2 1"]
#guard prints ["var xs: List[Int] = [8, 9]", "print(consume(xs^), same(p).a)"]
  ["consume", "same", "2 1"]
#guard prints ["print(same(p).a, arg(7), same(p).a + setit(p))"]
  ["same", "arg 7", "same", "100 7 107"]
#guard prints ["print(~p.a, same(p).a)"] ["same", "-2 1"]
#guard prints ["print(~1, same(p).a)"] ["same", "-2 1"]
#guard prints ["print(p.l[0], same(p).a)"] ["same", "4 1"]
#guard prints ["print(same(p).a < 3, same(p).a)"] ["same", "same", "True 1"]
#guard prints ["print(False and same(p).a == 1)", "print(True or same(p).a == 1)"] ["False", "True"]
#guard prints ["print(True and same(p).a == 1)", "print(False or same(p).a == 1)"]
  ["same", "True", "same", "True"]
#guard prints ["while same(p).a < 3:", "    p.a += 1", "print(p.a)"] ["same", "same", "same", "3"]
#guard prints ["print(p.l[same(p).a])"] ["same", "5"]
#guard prints ["var xs: List[Int] = [4, 5]", "xs[same(p).a] += arg(12)", "print(xs)"]
  ["same", "arg 12", "[4, 17]"]
#guard prints ["same(p).l[arg(0)] += arg(6)", "print(p.l)"] ["same", "arg 0", "arg 6", "[10, 5]"]
#guard prints ["print(arg(2), same(p).l[0], same(p).me().i.b)"] ["arg 2", "same", "same", "2 4 2"]
-- A parenthesized operator expression is a receiver too, checked as a
-- value (#238).
#guard rejects ["print((p.a + 1).b)"] (.unknownAttribute "Int" "b")
-- The bound name is one that the source does not use.
#guard prints ["var __call_ref1 = 7", "print(same(p).a, __call_ref1)"] ["same", "1 7"]

-- Never move a call across a computed target index or an earlier field error.
#guard prints ["var a = [0, 0, 0]", "var i = 0", "a[i] = change(i, p).a", "print(a, i)"] ["[1, 0, 0] 1"]
-- The pin reads i early for List (element 0), late for S (set 1 1).
#guard prints ["var s = S(0)", "var i = 0", "s[i] = change(i, p).a"] ["set 1 1"]
#guard prints ["var s = S(0)", "s[0] = same(p).a"] ["same", "set 0 1"]
#guard rejects ["print(p.z, same(p, 1).a)"] (.unknownAttribute "P" "z")
#guard prints ["var a = [0]", "a[0] = same(p).a", "print(a)"] ["same", "[1]"]
#guard rejects ["ref __call_ref_arbitrary = len([1])"] (.escapingReference "main")
#guard rejects ["ref __call_ref1 = len([1])"] (.escapingReference "main")

-- A getter that already denotes a place needs no second dereference.
#guard prints ["var xs: List[List[Int]] = [[7]]", "print(xs.__getitem__(0)[0])"] ["7"]
#guard prints ["var g = arg", "print(arg(1), g(2).copy())"] ["arg 1", "arg 2", "1 2"]
#guard prints ["p.a = 0", "var n = 5", "n[same(p).a] += 1", "same(p).a[0] += 1", "print(n, p.a)"]
  ["same", "same", "6 1"]

-- Printing groups replaced initializers together. A different order of
-- methods must leave the call identities within each body unchanged.
#guard (parseRaw ("struct S:\n    var a: Int\n" ++
  "    def __init__(out self, p: S):\n        self.a = f(p).a\n" ++
  "    def middle(self):\n        print(f(self).a)\n" ++
  "    def __init__(out self):\n        self.a = 1\n")).toOption.any (·.roundTrips)

end MojoGrimoireTest.Parse.RefCallPlaces
