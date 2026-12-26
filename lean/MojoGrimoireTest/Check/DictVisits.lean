import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of references into a dictionary beside loops over it (#1822). Each verdict is the pinned compiler's for the
program.
-/

namespace MojoGrimoireTest.Check.DictVisits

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

/-- A program that visits `d` as `visit` says between the making of a reference to a value and its last use. -/
private def across (visit : String) : List String :=
  ["def main() raises:", "    var d = {1: 2, 3: 4}", "    ref r = d[1]", s!"    for x in {visit}:", "        pass",
   "    print(r)"]

-- The start of a loop over a dictionary that can change ends the references to its values.
#guard ["d", "d.keys()", "d.values()", "d.items()", "reversed(d)"].all fun v =>
  rejects (across v) (· matches .invalidatedReference _)
#guard prints (across "d.copy()") ["2"]

/-- A program that visits the parameter `d`, passed as `conv` says. -/
private def inside (conv : String) : List String :=
  [s!"def f({conv}d: Dict[Int, Int]) raises:", "    ref r = d[1]", "    for k in d:", "        print(k)", "    print(r)",
   "def main() raises:", "    var d = {1: 2}", "    f(d)"]

-- One that only reads has an iterator that only reads.
#guard prints (inside "") ["1", "2"]
#guard rejects (inside "mut ") (· matches .invalidatedReference _)

/-- A program with a loop whose variable is `x`, which runs `body`. -/
private def looping (body : List String) : List String :=
  ["def main() raises:", "    var d: Dict[Int, List[Int]] = {1: [2], 3: [4]}", "    for ref x in d.values():"] ++
    body.map ("        " ++ ·)

-- The variable of a loop has the origin of the dictionary, so another loop over it, or a change, does not end it.
#guard prints (looping ["for k in d:", "    pass", "print(x[0])"]) ["2", "4"]
#guard prints (looping ["d[1] = [7]", "print(len(x))", "break"]) ["1"]
#guard rejects (looping ["ref r = x[0]", "for k in d:", "    pass", "print(r)"]) (· matches .invalidatedReference _)
#guard rejects (looping ["ref r = d[1]", "x.append(1)", "print(len(r))"]) (· matches .invalidatedReference _)

end MojoGrimoireTest.Check.DictVisits
