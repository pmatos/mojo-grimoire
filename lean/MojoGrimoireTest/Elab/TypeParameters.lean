import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Values of a type parameter at their last use (#1333, #1594,
`tests/sweep/type-parameter-copies/README.md`): they are copied, and the variable
dies, where a value of any other type moves.
-/

namespace MojoGrimoireTest.Elab.TypeParameters

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse

private def decls : List String := ["struct T(ImplicitlyCopyable):", "    var n: Int",
  "    def __init__(out self, n: Int):", "        self.n = n",
  "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", copy.n)",
  "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]

/-- The outcome of the declarations with `ls`. -/
private def outcome (ls : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)

#guard outcome ["def g[X: ImplicitlyCopyable & Deinitable](var a: X) -> X:", "    return a",
  "def main():", "    print(g(T(1)).n)"] == some (.finished ["copy 1", "del 1", "101", "del 101"])
#guard outcome ["def g(var a: T) -> T:", "    return a",
  "def main():", "    print(g(T(1)).n)"] == some (.finished ["move 1", "1", "del 1"])
-- A copy that nothing reads is made.
#guard outcome ["def g[X: ImplicitlyCopyable & Deinitable](var a: X):", "    var b = a", "    print(\"g\")",
  "def main():", "    g(T(1))"] == some (.finished ["copy 1", "del 1", "del 101", "g"])
-- A written transfer moves, and so does a value of a type built from the parameter.
#guard outcome ["def g[X: ImplicitlyCopyable & Deinitable](var a: X):", "    var b = [a^]", "    var c = b^", "    print(len(c))",
  "def main():", "    g(T(1))"] == some (.finished ["move 1", "move 1", "del 1", "1"])
-- The type parameter may be that of the struct around a static method.
#guard outcome ["struct S[X: ImplicitlyCopyable & Deinitable]:", "    @staticmethod", "    def g(var a: Self.X) -> Self.X:",
  "        return a", "def main():", "    print(S[T].g(T(1)).n)"] ==
  some (.finished ["copy 1", "del 1", "101", "del 101"])

end MojoGrimoireTest.Elab.TypeParameters
