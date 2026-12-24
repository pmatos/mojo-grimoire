import MojoGrimoire.Parse.Infer

/-!
Guards for the work that inference saves in a long program: the tables of its
names (`MojoGrimoire.Core.Program.indexed`), and the rounds that look only at
the bodies which use a new declaration (`MojoGrimoire.Parse.withAllNeeded`).
A short program has neither, so each guard compares a program with the same
one made long by functions that nothing calls.
-/

namespace MojoGrimoireTest.Parse.LongPrograms

open MojoGrimoire.Core MojoGrimoire.Parse

/-- Functions that nothing calls, enough to make a program long. -/
private def idle : List String :=
  (List.range 40).flatMap fun i => [s!"def idle{i}(x: Int) -> Int:", s!"    return x + {i}"]

/-- Whether the program of `lines` has the same declarations, in the same
order, when it is long, among them each of `needed`. -/
private def same (lines needed : List String) : Bool :=
  let text (ls : List String) := "\n".intercalate ls ++ "\n"
  match parse (text lines), parse (text (lines ++ idle)) with
  | .ok short, .ok long =>
    !short.isLong && long.isLong && short.structs == long.structs &&
      short.funs == long.funs.filter (!·.name.startsWith "idle") &&
      needed.all ((short.funs.map (·.name) ++ short.structs.map (·.name)).contains ·)
  | _, _ => false

-- A sort needs a function that needs others.
#guard same ["def main():", "    var xs = [3, 1, 2]", "    sort(xs)", "    print(xs[0])"]
  ["$sort_part[Array[Int, 3]]", "$sort_less[Array[Int, 3]]"]

-- Tuples inside tuples, one of them only in the result of another function.
#guard same ["def pair(n: Int) -> Tuple[Int, Tuple[Bool, Int]]:", "    return (n, (True, n))",
    "def main():", "    var t = pair(2)", "    var u = (t[1], (t[0], \"a\"))", "    print(u[1][1], max(t[0], 3))"]
  ["Tuple[Int, Tuple[Bool, Int]]", "$max[Int, Int]"]

-- A method of a struct, and two functions of one name.
#guard same ["struct S:", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = min(n, 9)",
    "    def both(self) -> Int:", "        var t = (self.n, 1.5)", "        return t[0] + f(self.n)",
    "def f(x: Int) -> Int:", "    return x", "def f(x: Bool) -> Int:", "    return 1",
    "def main():", "    print(S(4).both(), f(True))"]
  ["$min[Int, Int]", "S"]

end MojoGrimoireTest.Parse.LongPrograms
