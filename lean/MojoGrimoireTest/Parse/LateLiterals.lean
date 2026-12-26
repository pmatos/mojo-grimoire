import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
List literals passed as views (#1225): when their elements are read, which literals
of literals fit, and which copies are moves. The programs are among those of
`tests/sweep/viewed-literals/`.
-/

namespace MojoGrimoireTest.Parse.LateLiterals

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `T` prints when it is copied and destroyed, and `up` changes what it is given. -/
private def declarations : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)", "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def up(mut x: Int) -> Int:", "    x += 1", "    return x",
   "def eat(var t: T) -> Int:", "    return t.n",
   "def f(s: Span[Int, _], n: Int):", "    print(s, n)",
   "def same(s: Span[Int, _], n: Int) -> Span[Int, s.origin]:", "    return s",
   "def see(s: Span[T, _], n: Int) -> Span[T, s.origin]:", "    return s",
   "def lists(s: Span[List[Float64], _]):", "    print(len(s), len(s[0]))"]

/-- The outcome of `main` with the lines `body`, after the declarations. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (declarations ++ "def main():" :: body.map ("    " ++ ·)))).toOption.map (run · 100000)

-- The list is made once every argument is evaluated, and an operator gives its value before.
#guard outcome ["var x = 1", "f([x, x + 1], up(x))"] == some (.finished ["[2, 2] 2"])
#guard outcome ["var x = 1", "print(same([x], up(x)))"] == some (.finished ["[2]"])
#guard outcome ["var xs = [1, 2]", "ref r = xs[0]", "f([r], up(xs[0]))"] == some (.finished ["[2] 2"])
-- A view that the program writes is made in its turn.
#guard outcome ["var x = 1", "f(Span([x]), up(x))"] == some (.finished ["[1] 2"])
#guard outcome ["var x = 1", "f([x][:], up(x))"] == some (.finished ["[1] 2"])
-- A variable that a later argument moves away is gone when the list is made.
#guard outcome ["var t = T(1)", "print(len(see([t], eat(t^))))"] matches some (.rejected ⟨"main", .uninitializedUse _⟩)
-- At its last use a variable moves into the list, also when a variable keeps the view.
#guard outcome ["var t = T(1)", "var v = see([t], 4)", "print(v[0].n)", "print(\"m\")"] ==
  some (.finished ["1", "del 1", "m"])
#guard outcome ["var t = T(1)", "var v = see([t], 4)", "print(v[0].n, t.n)"] ==
  some (.finished ["copy 1", "101 1", "del 101", "del 1"])
-- Literals of one length make lists, with the type of the elements that the view shows.
#guard outcome ["lists([[1, 2], [2.5, 3]])"] == some (.finished ["2 2"])
#guard outcome ["lists([List[Float64](), [], [2.5, 3]])"] == some (.finished ["3 0"])
#guard outcome ["lists([[1, 2], [3]])"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard outcome ["var x = 1", "lists([[x]])"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)

end MojoGrimoireTest.Parse.LateLiterals
