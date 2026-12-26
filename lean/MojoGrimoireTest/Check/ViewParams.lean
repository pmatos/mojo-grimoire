import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
`ref` and `mut` parameters that take a view (#1225): what each accepts, what a function
may do with one, and views that the caller decides about. The programs are among those of
`tests/sweep/view-parameters/`.
-/

namespace MojoGrimoireTest.Check.ViewParams

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of the program with the lines `ls`. -/
private def outcome (ls : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate ls)).toOption.map (run · 100000)

/-- The outcome of `main` with the lines `body`, after functions that take a view `ref` or
`mut`, with and without `mut=True`. -/
private def passes (body : List String) : Option Outcome :=
  outcome <| ["def rf(ref s: Span[Int, _]):", "    print(\"rf\", s)",
    "def mu(mut s: Span[Int, _]):", "    s = s[1:]",
    "def rw(ref s: Span[mut=True, Int, _]):", "    s[0] = 7",
    "def rf2(ref s: Span[Int, _], n: Int):", "    print(s, n)",
    "def txt(ref s: StringSpan):", "    print(s)", "def main():",
    "    var xs: List[Int] = [1, 2]", "    var v = xs[:]"] ++ body.map ("    " ++ ·)

/-- The outcome of a function whose parameter is `prm`, with the lines `body`, called with
a view of a list that may change. -/
private def inside (prm : String) (body : List String) : Option Outcome :=
  outcome <| [s!"def g({prm}):"] ++ body.map ("    " ++ ·) ++
    ["def main():", "    var xs: List[Int] = [1, 2]", "    var v = xs[:]", "    g(v)", "    print(xs)"]

-- A `ref` parameter takes a view, which it may change where it says so, and converts nothing.
#guard passes ["rf(v)", "rf(xs[1:])", "rw(xs[1:])", "print(xs)"] == some (.finished ["rf [1, 2]", "rf [2]", "[1, 7]"])
#guard passes ["rf(xs)"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard passes ["txt(\"ab\")"] == some (.finished ["ab"])
-- A literal has no initializer, which is found after the misfits of the other arguments.
#guard passes ["rf([1, 2])"] matches some (.rejected ⟨"main", .noMatchingInit _⟩)
#guard passes ["rf2(n=\"a\", s=[1])"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard passes ["rf([])"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard passes ["rw([1, 2])"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
-- A view of a temporary only reads its elements.
#guard passes ["rw([1, 2][:])"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
-- A `mut` parameter takes a variable that may be assigned another view, and no value.
#guard passes ["mu(v)", "print(v)"] == some (.finished ["[2]"])
#guard passes ["mu(xs[:])"] matches some (.rejected ⟨"main", .immutablePlace _⟩)
#guard passes ["mu(xs)"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
-- Neither a `read` nor a `ref` parameter may be assigned, and a `read` one is no place.
#guard inside "ref s: Span[mut=True, Int, _]" ["s[0] = 9"] == some (.finished ["[9, 2]"])
#guard inside "ref s: Span[mut=True, Int, _]" ["s = s[1:]"] matches some (.rejected ⟨"g", .immutablePlace _⟩)
#guard inside "s: Span[Int, _]" ["ref r = s", "print(r)"] matches some (.rejected ⟨"g", .escapingReference ..⟩)
-- A view that the caller decides about counts as one that may change its elements.
#guard inside "s: Span[Int, _]" ["print(s[0], s)"] matches some (.rejected ⟨"g", .argumentExclusivity ..⟩)
#guard inside "s: Span[Int, _]" ["print(String(s, s[0]))"] matches some (.rejected ⟨"g", .argumentExclusivity ..⟩)
#guard inside "s: Span[mut=False, Int, _]" ["print(s[0], s)"] == some (.finished ["1 [1, 2]", "[1, 2]"])
#guard inside "s: Span[Int, _]" ["print(s == s, len(s))"] == some (.finished ["True 2", "[1, 2]"])
#guard inside "s: Span[Int, _]" ["s.fill(3)"] matches some (.rejected ⟨"g", .unprovenConstraint _⟩)
#guard inside "s: Span[mut=False, Int, _]" ["s.fill(3)"] matches some (.rejected ⟨"g", .violatedConstraint ..⟩)

-- The name that a loop gives to a view may not change; a `for var` name may.
private def looped (head : String) : Option Outcome :=
  outcome ["def f(mut v: StringSpan):", "    print(v)", "def main():", "    var s: String = \"a b\"",
    s!"    {head} s.split():", "        f(c)"]
#guard looped "for c in" matches some (.rejected ⟨"main", .immutablePlace _⟩)
#guard looped "for var c in" == some (.finished ["a", "b"])

end MojoGrimoireTest.Check.ViewParams
