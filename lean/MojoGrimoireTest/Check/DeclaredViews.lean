import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Views whose type names their origin (#1225): variables with no initial value, values with
another origin, and references to a view that a place holds. The programs are among those
of `tests/sweep/declared-views/`.
-/

namespace MojoGrimoireTest.Check.DeclaredViews

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of the program with the lines `ls`. -/
private def outcome (ls : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate ls)).toOption.map (run · 100000)

/-- The outcome of `main` with the lines `body`, after a list `xs` and a view `a` of its
elements with no value. -/
private def late (body : List String) : Option Outcome :=
  outcome <| ["def main():", "    var xs: List[Int] = [1, 2, 3]", "    var ys: List[Int] = [4]",
    "    var a: Span[Int, origin_of(xs[0])]"] ++ body.map ("    " ++ ·)

-- An assignment on every path is enough, and the view is then as any other.
#guard late ["if len(ys) > 2:", "    a = xs[1:]", "else:", "    a = xs[:1]", "a[0] = 9", "print(xs)"]
  == some (.finished ["[9, 2, 3]"])
#guard late ["if len(ys) > 2:", "    a = xs[1:]", "print(a[0])"]
  matches some (.rejected ⟨"main", .uninitializedUse _⟩)
-- The type alone does not keep the list as it is.
#guard late ["xs.append(5)", "a = xs", "print(a)"] == some (.finished ["[1, 2, 3, 5]"])
-- A view of other elements is no value of the type, and a list converts by an initializer.
#guard late ["a = ys[:]", "print(a)"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard late ["a = ys", "print(a)"] matches some (.rejected ⟨"main", .unprovenConstraint _⟩)
#guard late ["var b: Span[Int, _]", "print(ys)"] matches some (.rejected ⟨"main", .invalidType ..⟩)

/-- The outcome of `main` with the lines `body`, after a tuple, an `Optional` and a struct
that hold a view of the list `xs`. -/
private def held (body : List String) : Option Outcome :=
  outcome <| ["struct H[o: Origin[mut=True]]:", "    var v: Span[Int, Self.o]",
    "    def __init__(out self, v: Span[Int, Self.o]):", "        self.v = v",
    "    def __deinit__(deinit self):", "        print(\"del\")",
    "def up(n: Int) -> Int:", "    print(\"up\", n)", "    return n",
    "def cut(mut s: Span[Int, _]):", "    s = s[1:]", "def main():",
    "    var xs: List[Int] = [1, 2, 3]"] ++ body.map ("    " ++ ·)

-- A reference to the place that holds a view may give it another view, and so may a `mut` parameter.
#guard held ["var t = (xs[:], 1)", "ref r = t[0]", "r = xs[1:]", "cut(t[0])", "print(t[0])"]
  == some (.finished ["[3]"])
#guard held ["var o: Optional[Span[Int, origin_of(xs[0])]] = xs[:]", "ref r = o.value()", "r[0] = 5", "print(xs)"]
  == some (.finished ["[5, 2, 3]"])
-- A write calls what the index calls, reads the view, and only then evaluates the value.
#guard held ["var h = H(xs[:])", "h.v[up(0)] = up(5)", "print(xs)"]
  == some (.finished ["up 0", "del", "up 5", "[5, 2, 3]"])

-- A generic function takes the place that holds a view by reference, and gives it back.
#guard outcome ["def g[T: AnyType](ref x: T) -> ref [x] T:", "    return x", "def main():",
    "    var xs: List[Int] = [1, 2]", "    var a = xs[:]", "    g(a) = xs[1:]", "    print(a)"]
  == some (.finished ["[2]"])

/-- The outcome of a function that assigns the lines `body`, called with two views of one list. -/
private def assigned (body : String) : Option Outcome :=
  outcome ["def g(var a: Span[Int, _], b: Span[Int, _], ys: List[Int]):", "    " ++ body, "def main():",
    "    var xs: List[Int] = [1, 2]", "    g(xs[:], xs[:], [3])"]

-- Nothing shows that two origins that a caller gives are the same.
#guard assigned "a = b" matches some (.rejected ⟨"g", .unprovenConstraint _⟩)
#guard assigned "a = ys" matches some (.rejected ⟨"g", .typeMismatch ..⟩)

end MojoGrimoireTest.Check.DeclaredViews
