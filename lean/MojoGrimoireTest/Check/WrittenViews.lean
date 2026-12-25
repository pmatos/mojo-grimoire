import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of views whose type names a whole variable, and of parameters whose types name another parameter (#1822). Each verdict is the pinned compiler's for the
program.
-/

namespace MojoGrimoireTest.Check.WrittenViews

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

#guard prints
  ["def main():", "    var a = [3, 4]", "    var v: Span[Int, origin_of(a)] = Span(a)", "    a[0] = 5", "    print(v[0])"]
  ["5"]

#guard rejects
  ["def main():", "    var a: List[Int] = [3, 4]", "    var v: Span[Int, origin_of(a)] = Span(a)", "    print(v[0])"]
  (· matches .typeMismatch ..)

#guard rejects
  ["def main():", "    var a: List[Int] = [3, 4]", "    var v: ImmSpan[Int, origin_of(a)] = Span(a)", "    print(v[0])"]
  (· matches .unprovenConstraint _)

#guard rejects
  ["def main():", "    var a: List[Int] = [3, 4]", "    var v = Span[Int, origin_of(a)](a)", "    print(v[0])"]
  (· matches .noMatchingInit _)

-- A store through the view that a call returns.
#guard prints
  ["def g(mut l: List[Int]) -> Span[Int, origin_of(l[0])]:", "    return Span(l)", "", "",
    "def main():", "    var a: List[Int] = [3, 4]", "    g(a)[0] = 9", "    g(a)[1] += 1", "    print(a[0], a[1])"]
  ["9 5"]

-- Only a `ref` parameter stands for the variable of the caller in the type of another.
#guard rejects
  ["def g(l: List[Int], s: ImmSpan[Int, origin_of(l[0])]) -> Int:", "    return s[0]", "", "",
    "def main():", "    var a: List[Int] = [3, 4]", "    print(g(a, Span(a)))"]
  (· matches .typeMismatch ..)

#guard prints
  ["def g(ref l: List[Int], s: ImmSpan[Int, origin_of(l[0])]) -> Int:", "    return s[0]", "", "",
    "def main():", "    var a: List[Int] = [3, 4]", "    print(g(a, Span(a)))"]
  ["3"]

end MojoGrimoireTest.Check.WrittenViews
