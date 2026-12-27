import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of when the subscripts read late move, change and read beside the other operands (#1582). Each expected
outcome is the compiler's (the pinned nightly), as the `t_*` probes of `tests/sweep/operand-order` record it.
-/

namespace MojoGrimoireTest.Parse.LateGetterTurns

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- `A`, whose getter takes its index `var`, and `M`, whose getter changes its index. -/
private def lib : List String := [
  "struct C(ImplicitlyCopyable, Movable):",
  "    var n: Int",
  "    def __init__(out self, n: Int): self.n = n",
  "    def __init__(out self, *, copy: Self): self.n = copy.n; print(\"copy\", self.n)",
  "    def __deinit__(deinit self): print(\"del\", self.n)",
  "struct A(Movable):",
  "    var v: Int",
  "    def __init__(out self): self.v = 0",
  "    def __getitem__(self, var c: C) -> Int: print(\"get\", c.n); return c.n",
  "    def __setitem__(mut self, var c: C, x: Int): self.v = x",
  "struct M(Movable):",
  "    var v: Int",
  "    def __init__(out self): self.v = 0",
  "    def __getitem__(self, mut xs: List[Int]) -> Int: xs.append(1); print(\"grow\"); return 7",
  "    def __setitem__(mut self, mut xs: List[Int], x: Int): self.v = x",
  "def two(n: Int, m: Int): print(n, m)",
  "def kept(var n: Int, ref m: Int): print(n, m)"]

/-- What the program with `lib` and the lines `body` prints, or the class of its rejection. -/
private def outcome (body : List String) : Option (List String) :=
  match parseSubset ("\n".intercalate (lib ++ body)) with
  | .ok prog => match run prog 1000000 with
    | .finished ls => some ls
    | .rejected ⟨_, .uninitializedUse _⟩ => some ["uninitializedUse"]
    | .rejected ⟨_, .invalidatedReference _⟩ => some ["invalidatedReference"]
    | _ => none
  | .error _ => none

-- The getter moves `c` when it is called: the literal is built by then, and a plain place is read afterwards.
#guard outcome ["def main():", "    var a = A()", "    var c = C(3)", "    print([c.n, 1], a[c^])"] ==
  some ["get 3", "del 3", "[3, 1] 3"]
#guard outcome ["def main():", "    var a = A()", "    var c = C(3)", "    two(c.n, a[c^])"] ==
  some ["uninitializedUse"]

-- A getter whose value a `ref` parameter takes is called before the copies are made.
#guard outcome ["def main():", "    var m = M()", "    var xs: List[Int] = [5]", "    kept(xs[0], m[xs])"] ==
  some ["invalidatedReference"]

-- `in` reads its right operand first, and a literal is built before the getters beside it are called.
#guard outcome ["def main():", "    var m = M()", "    var xs: List[Int] = [5]", "    print(m[xs] in [xs[0]])"] ==
  some ["grow", "False"]
#guard outcome ["def main():", "    var m = M()", "    var xs: List[Int] = [5]", "    print([xs[0]], m[xs])"] ==
  some ["grow", "[5] 7"]

-- A literal copies what it reads before it moves what it takes.
#guard outcome ["def main():", "    var c = C(3)", "    var l = [c^, c]", "    print(len(l))"] ==
  some ["copy 3", "del 3", "del 3", "2"]

end MojoGrimoireTest.Parse.LateGetterTurns
