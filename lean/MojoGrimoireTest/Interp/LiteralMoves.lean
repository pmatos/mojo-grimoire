import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the moves of a literal's elements into it (#1891), wherever the
literal stands. Each expected output is the pinned compiler's; the probes
under `tests/sweep/list-members/` hold more.
-/

namespace MojoGrimoireTest.Interp.LiteralMoves

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program prints, on one line, whose `main` has the body
`body`, for a struct `T` whose copy, move and destruction each print. -/
private def printed (body : List String) : Option String :=
  let lines := ["struct T(ImplicitlyCopyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 10",
    "        print(\"c\", copy.n)",
    "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n",
    "        print(\"m\", move.n)",
    "    def __deinit__(deinit self):", "        print(\"d\", self.n)", "def look(xs: List[T]):",
    "    print(\"look\", len(xs))", "def main():"] ++ body.map ("    " ++ ·)
  match parse ("\n".intercalate lines) with
  | .ok prog => match run prog 100000 with
    | .finished out => some (" ".intercalate out)
    | _ => none
  | .error _ => none

-- A stored literal moves its elements in, once all are evaluated.
#guard printed
    ["var xs: List[T] = [T(1), T(2)]", "print(\"|\", len(xs))"] ==
  some "m 1 m 2 d 1 d 2 | 2"

-- So does one that is an argument, borrowed or taken.
#guard printed
    ["look([T(1), T(2)])", "var xs = List[List[T]]()", "xs.append([T(3)])",
     "print(\"|\", len(xs))"] ==
  some "m 1 m 2 look 2 d 1 d 2 m 3 d 3 | 1"

-- A variable moved at its last use moves once before, and `x^` does not.
#guard printed
    ["var a = T(1)", "var b = T(2)", "look([a, T(3), b^])"] ==
  some "m 1 m 1 m 3 m 2 look 3 d 1 d 3 d 2"

-- An element that is copied moves in after its copy.
#guard printed
    ["var ys: List[T] = [T(1)]", "print(\"|\")", "look([ys[0], T(2)])",
     "print(\"|\", ys[0].n)"] ==
  some "m 1 | c 1 m 11 m 2 look 2 d 11 d 2 | 1 d 1"

-- The move of a variable's last use and the copy of an element happen in
-- the order of the elements.
#guard printed
    ["var a = T(1)", "var ys: List[T] = [T(2)]", "print(\"|\")", "look([a, ys[0]])",
     "print(\"|\", ys[0].n)"] ==
  some "m 2 | m 1 c 2 m 1 m 12 look 2 d 1 d 12 | 2 d 2"

-- A literal in another one moves its elements too, and is not moved itself.
#guard printed
    ["var xs: List[List[T]] = [[T(1)], [T(2)]]", "print(\"|\", len(xs))"] ==
  some "m 1 m 2 d 1 d 2 | 2"

end MojoGrimoireTest.Interp.LiteralMoves
