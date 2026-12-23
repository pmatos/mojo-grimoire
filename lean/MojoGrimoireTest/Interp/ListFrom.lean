import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `List[T](e)` for elements whose copies and moves show (#1829): it
copies each element of `e`, and leaves `e` as it was. Each expected output
is the pinned compiler's; the probes under `tests/sweep/list-members/`
hold more.
-/

namespace MojoGrimoireTest.Interp.ListFrom

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program prints, on one line, whose `main` has the body
`body`, for a struct `T` whose copy, move and destruction each print. -/
private def printed (body : List String) : Option String :=
  let lines := ["struct T(Copyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 10",
    "        print(\"c\", copy.n)",
    "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n",
    "        print(\"m\", move.n)",
    "    def __deinit__(deinit self):", "        print(\"d\", self.n)", "",
    "def main():"] ++ body.map ("    " ++ ·)
  match parse ("\n".intercalate lines) with
  | .ok prog => match run prog 100000 with
    | .finished out => some (" ".intercalate out)
    | _ => none
  | .error _ => none

-- `List[T](e)` copies each element, moves it three times, and leaves `e`.
#guard printed
    ["var xs: List[T] = [T(1), T(2)]", "print(\"|\")", "var ys = List[T](xs)",
     "print(\"|\", xs[0].n, ys[0].n)"] ==
  some "m 1 m 2 | c 1 m 11 m 11 m 11 c 2 m 12 m 12 m 12 | 1 11 d 11 d 12 d 1 d 2"

-- The value of `ys^` dies once the list is done.
#guard printed
    ["var xs: List[T] = [T(1)]", "print(\"|\")", "var ys = List[T](xs^)",
     "print(\"|\", ys[0].n)"] ==
  some "m 1 | c 1 m 11 m 11 m 11 d 1 | 11 d 11"

end MojoGrimoireTest.Interp.ListFrom
