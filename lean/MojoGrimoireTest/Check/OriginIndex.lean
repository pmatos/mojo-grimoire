import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the index in an origin that a program writes (#1822). Each verdict is the pinned compiler's for the
program.
-/

namespace MojoGrimoireTest.Check.OriginIndex

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program of the lines `lines` gives: its output or its error. A program outside the subset gives
neither. -/
private def outcome (lines : List String) : Option (List String ⊕ CheckError) :=
  match parseSubset ("\n".intercalate lines ++ "\n") with
  | .ok prog => match run prog 100000 with
    | .finished out => some (.inl out)
    | .rejected r => some (.inr r.error)
    | _ => none
  | .error (.rejected r) => some (.inr r.error)
  | .error _ => none

private def prints (lines out : List String) : Bool :=
  match outcome lines with
  | some (.inl found) => found == out
  | _ => false

private def rejects (lines : List String) (e : CheckError → Bool) : Bool :=
  match outcome lines with
  | some (.inr found) => e found
  | _ => false

/-- The program whose function `f` returns a reference to an element of `xs`, with the index `i` in its origin. -/
private def refers (i : String) : List String :=
  ["def k(i: Int) -> Int:", "    return i", "", "",
    "def ks(i: Int) -> String:", "    return \"a\"", "", "",
    s!"def f(ref xs: List[Int], i: Int, t: String, zs: List[String]) -> ref [xs[{i}]] Int:", "    return xs[1]", "", "",
    "def main():", "    var xs: List[Int] = [1, 2]", "    var zs: List[String] = [\"a\"]", "    f(xs, 1, \"a\", zs) = 5",
    "    print(xs[1])"]

#guard ["i + 1", "-i", "(i + 1) * 2", "xs[0]", "xs[i + 1]", "len(zs)", "k(i)", "1.5 + 1", "Int(t)"].all fun i => prints (refers i) ["5"]

#guard ["t + t", "ks(i)", "zs[0]", "\"x\"", "Int"].all fun i => rejects (refers i) (· matches .noMatchingMethod _)

#guard ["i + zz", "zz(1)", "len(zz)"].all fun i => rejects (refers i) (· matches .unknownVariable "zz")

-- An index is an expression: calls with their arguments, operators, lists and slices inside it.
#guard ["k(k(i))", "k(i=i)", "zs.count(t)", "t.byte_length()", "xs[0:1][0]", "[1, 2][i]", "[i, 1]", "(t, i)[1]", "(1, 2)[5]",
  "i if t else 1", "1 + 2 * i ** 2 - -i", "k(1.5)"].all fun i => prints (refers i) ["5"]

#guard ["k()", "k(1, 2)"].all fun i => rejects (refers i) (· matches .arityMismatch ..)

#guard ["k(t)", "i + t", "i + ks(i)", "[t, 1][0]", "t if i else i"].all fun i => rejects (refers i) (· matches .typeMismatch ..)

#guard ["-t", "i.zz()", "i.zz"].map (fun i => (outcome (refers i)).map fun
  | .inr (.missingMethod ..) => 1
  | .inr (.unknownAttribute ..) => 2
  | _ => 0) == [some 1, some 2, some 2]

-- Nothing changes a `ref` parameter there, not even a call that never runs.
#guard rejects (refers "xs.pop()") (· matches .noMatchingMethod "pop")

#guard ["0:1", ":", "i:"].all fun i => rejects (refers i) (· matches .escapingReference _)

/-- The program with a pointer to `t[1]`, for a tuple `t` of two numbers, whose type has the origin `t[i]`. -/
private def tupled (i : String) : List String :=
  ["def main():", "    var i = 1", "    var t = (1, 2)", s!"    var p: Pointer[Int, origin_of(t[{i}])] = Pointer(to=t[1])",
    "    print(p[])"]

-- Each element of a tuple is a place of its own, whose number is known before the program runs.
#guard ["1", "0 + 1", "idx=1", "1,", "3 & 1", "1 if 2 > 1 else 0", "Int(1)"].all fun i => prints (tupled i) ["2"]

#guard ["0", "-1", "True", "0:1", "min(1, 2)", "1 // 0"].all fun i => rejects (tupled i) (· matches .typeMismatch ..)

#guard rejects (tupled "i") (· matches .valueAsType _) && rejects (tupled "Int(\"1\")") (· matches .raisingCall)

#guard ["", "0, 1"].all fun i => rejects (tupled i) (· matches .arityMismatch ..)

/-- The program with a pointer to `g[1, 0]`, for a struct whose `__getitem__` takes two arguments, whose type has the
origin `g[i]`. -/
private def twofold (i : String) : List String :=
  ["struct G:", "    var xs: List[Int]", "", "    def __init__(out self):", "        self.xs = [5, 6]", "",
    "    def __getitem__(ref self, i: Int, j: Int) -> ref[self.xs[0]] Int:", "        return self.xs[i + j]", "", "",
    "def main():", "    var g = G()", s!"    var p: Pointer[Int, origin_of(g[{i}])] = Pointer(to=g[1, 0])", "    print(p[])"]

#guard ["0, 1", "0, j=1", "j=0, i=1", "0, 1,"].all fun i => prints (twofold i) ["6"]

#guard ["", "0", "0, 1, 2", "0, x=1"].all fun i => rejects (twofold i) (· matches .arityMismatch ..)

#guard ["0:1, 1", "0, \"a\""].all fun i => rejects (twofold i) (· matches .typeMismatch ..)

/-- The index that the text `text` reads as. -/
private def index? (text : String) : Option IndexExpr :=
  match parseSubset ("\n".intercalate (refers text) ++ "\n") with
  | .ok prog => prog.funs.findSome? fun fd => (fd.origin.getD []).findSome? fun o => o.steps.findSome? fun
    | .indexBy i => some i
    | _ => none
  | .error _ => none

-- A chain of comparisons is an `and` of them, and `not in` turns `in` round.
#guard index? "zz < i < 3 and t not in zs" == some (.binary "and"
  (.binary "and" (.binary "<" (.var "zz") (.var "i")) (.binary "<" (.var "i") (.number "3")))
  (.unary "not" (.binary "in" (.var "t") (.var "zs"))))

-- The index is a part of the text of an origin in the type of a struct, and reads back from it and from its Mojo text.
#guard ["zz.a.i + xs[i]", "zz(ys, k=1)", "[zz, (1, i), 1.5]", "-zz.m(\"a\", True) if i else ~i", "zz[i:]", "i, 0:1, k=False",
  "byte=:i"].all fun text =>
  (index? text).any fun i =>
    heldStep? (heldStep (.indexBy i)) == some (.indexBy i) && index? i.show == some i

end MojoGrimoireTest.Check.OriginIndex
