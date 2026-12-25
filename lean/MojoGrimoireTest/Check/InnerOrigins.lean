import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the origins of values inside others: those of a dictionary and the fields of a list's elements, and of
pointers that a pointer with no tracked origin leads to (#1822). Each verdict is the pinned compiler's for the
program.
-/

namespace MojoGrimoireTest.Check.InnerOrigins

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

/-- A use `use` of a dictionary between the making of a pointer to one of its values and its last use. -/
private def between (use : String) : List String :=
  ["def main() raises:", "    var d = {1: 2, 3: 4}", "    var p = Pointer(to=d[1])", "    " ++ use, "    print(p[])"]

-- A change of the dictionary ends pointers to its values, whatever its key, and a change of a value does not.
#guard ["d[5] = 7", "d[1] = 7", "_ = d.pop(3)", "d.clear()", "d.update({7: 8})", "_ = d.setdefault(9, 1)"].all fun u =>
  rejects (between u) (· matches .invalidatedReference _)
#guard prints (between "d[1] += 7") ["9"]
#guard prints (between "p[] = 3") ["3"]
#guard prints (between "print(len(d), d[3], 3 in d)") ["2 4 True", "2"]

/-- A program that runs `use`, where `g` changes the value at `1` and gives 3. -/
private def changing (use : String) : List String :=
  ["def g(mut d: Dict[Int, Int]) -> Int:", "    d[1] = 9", "    return 3",
   "def two(a: Int, b: Int):", "    print(a, b)", "def put(mut a: Int, b: Int):", "    a += b",
   "def show(a: Pointer[Int, _], b: Int):", "    print(a[], b)",
   "def main() raises:", "    var d = {1: 1}", "    " ++ use, "    print(d[1])"]

-- `d[1]` as an argument is looked up once `g` has run, so the change ends no reference. A pointer to it is made before.
#guard prints (changing "two(d[1], g(d))") ["9 3", "9"]
#guard prints (changing "d[1] += g(d)") ["12"]
#guard prints (changing "put(d[1], g(d))") ["12"]
#guard rejects (changing "show(Pointer(to=d[1]), g(d))") (· matches .invalidatedReference _)

/-- A struct with a list, and a method that gives a reference with the origin `o` to the place `p`. -/
private def returned (o p : String) : List String :=
  ["@fieldwise_init", "struct E(Copyable):", "    var n: Int",
   "struct D:", "    var es: List[E]", "    var e: E",
   "    def __init__(out self):", "        self.es = [E(1), E(2)]", "        self.e = E(3)",
   s!"    def at(ref self, i: Int) -> ref [{o}] Int:", s!"        return {p}",
   "def main():", "    var d = D()", "    print(d.at(1))"]

-- A field is in the origin of its struct, but that of an element is not in the origin of the elements.
#guard prints (returned "self.e" "self.e.n") ["3"]
#guard prints (returned "self.es[0].n" "self.es[i].n") ["2"]
#guard rejects (returned "self.es[0]" "self.es[i].n") (· matches .escapingReference _)

-- What a pointer with no tracked origin leads to has none either.
#guard prints ["def main():", "    var x = 5",
  "    var p = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=x)))",
  "    var q: Pointer[Int, MutUntrackedOrigin] = Pointer(to=p[])", "    ref r = p[]",
  "    q = Pointer(to=r)", "    print(q[])", "    _ = x"] ["5"]

end MojoGrimoireTest.Check.InnerOrigins
