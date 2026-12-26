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

#guard ["t + t", "i + ks(i)", "zs[0]", "\"x\"", "Int"].all fun i => rejects (refers i) (· matches .noMatchingMethod _)

#guard ["i + zz", "zz(1)", "len(zz)"].all fun i => rejects (refers i) (· matches .unknownVariable "zz")

-- The index is a part of the text of an origin in the type of a struct.
#guard [[.value ["a", "i"], .element ["xs"]], [.result "k", .mention ["zs"]]].all fun (parts : List IndexPart) =>
  heldStep? (heldStep (.indexBy parts)) == some (.indexBy parts)

end MojoGrimoireTest.Check.OriginIndex
