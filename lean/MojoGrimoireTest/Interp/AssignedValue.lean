import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of what an assignment does to its value (#1594): the target is found
once, and the value is built there or moves there. Each expected output is
the pinned compiler's; the probes under `tests/sweep/assigned-values/` hold
more.
-/

namespace MojoGrimoireTest.Interp.AssignedValue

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
    "    def __deinit__(deinit self):", "        print(\"d\", self.n)",
    "def at(i: Int) -> Int:", "    print(\"at\", i)", "    return i",
    "def next(x: T) -> T:", "    return T(x.n + 1)",
    "def own(var x: T) -> T:", "    return T(x.n + 1)",
    "def may(x: T) raises -> T:", "    return T(x.n + 1)",
    "def main() raises:"] ++ body.map ("    " ++ ·)
  match parse ("\n".intercalate lines) with
  | .ok prog => match run prog 100000 with
    | .finished out => some (" ".intercalate out)
    | _ => none
  | .error _ => none

-- The index of the target is evaluated once.
#guard printed
    ["var xs: List[T] = [T(1), T(2)]", "var t = T(5)", "print(\"|\")", "xs[at(0)] = t^",
     "print(\"|\", len(xs))"] ==
  some "m 1 m 2 | at 0 d 1 m 5 d 5 d 2 | 2"

-- A new value is built in a variable, and moves into an element or into
-- the variable that it is made from.
#guard printed ["var a = T(1)", "a = T(a.n + 1)", "print(\"|\", a.n)"] == some "d 1 | 2 d 2"
#guard printed ["var a = T(1)", "a = next(a)", "print(\"|\", a.n)"] == some "d 1 m 2 | 2 d 2"
#guard printed ["var a = T(1)", "a = own(a^)", "print(\"|\", a.n)"] == some "d 1 m 2 | 2 d 2"

-- So does the result of a call that may raise, after its arguments die.
#guard printed
    ["var a = T(1)", "var b = T(5)", "print(a.n)", "a = may(b)", "print(\"|\", a.n)"] ==
  some "1 d 1 d 5 m 6 | 6 d 6"

-- `a = a` moves the value out and back.
#guard printed ["var a = T(1)", "a = a", "print(\"|\", a.n)"] == some "m 1 m 1 | 1 d 1"

end MojoGrimoireTest.Interp.AssignedValue
