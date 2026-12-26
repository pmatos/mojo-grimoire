import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of origins of the values of a dictionary (#1822): one that a program writes with a subscript, and that of a pointer to
the variable of a loop. Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Check.DictOrigins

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

/-- A program with a dictionary `d`, and the lines `lines` in its `main`. -/
private def dict (lines : List String) : List String :=
  "def main() raises:" :: (["var d: Dict[String, Int] = {\"a\": 1, \"b\": 2}", "var k = String(\"a\")", "var n = 1"] ++ lines).map ("    " ++ ·)

/-- The pointer `q` to a value of `d` whose type names the index `i`. -/
private def named (i : String) : String := s!"var q: Pointer[Int, origin_of(d[{i}])] = Pointer(to=d[\"b\"])"

#guard ["\"a\"", "\"none\"", "k", "k + \"x\"", "String(\"a\")"].all fun i => prints (dict [named i, "print(q[], k, n)"]) ["2 a 1"]

#guard ["1", "n", "n + 1"].all fun i => rejects (dict [named i, "print(q[], k, n)"]) (· matches .typeMismatch ..)

#guard rejects (dict [named "\"a\"", "d[\"c\"] = 5", "print(q[], k, n)"]) (· matches .invalidatedReference _)

-- A pointer to the variable of a loop has the origin of the dictionary, and reads only without `ref`.
#guard prints (dict ["for v in d.values():", "    var s: ImmPointer[Int, origin_of(d)] = Pointer(to=v)", "    print(s[], k, n)"])
  ["1 a 1", "2 a 1"]

#guard prints (dict ["for ref v in d.values():", "    var s = Pointer(to=v)", "    s[] += 1", "print(d[\"a\"], k, n)"]) ["2 a 1"]

#guard rejects (dict ["for v in d.values():", "    var s = Pointer(to=v)", "    s[] += n", "print(k)"]) (· matches .immutablePlace _)

/-- A program with a struct whose subscript gives `result`. -/
private def own (result : String) : List String :=
  ["struct G:", "    var xs: List[Int]", "", "    def __init__(out self):", "        self.xs = [5, 6]", "",
    s!"    def __getitem__(ref self, i: Int) -> {result}:", "        return self.xs[i]", "", "",
    "def main():", "    var g = G()", "    var q: Pointer[Int, origin_of(g[0])] = Pointer(to=g.xs[1])", "    print(q[])"]

#guard prints (own "ref [self.xs[0]] Int") ["6"]

#guard rejects (own "Int") (· matches .escapingReference _)

end MojoGrimoireTest.Check.DictOrigins
