import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `s[k]` whose getter returns a reference to `k`: a change goes through the reference when `k` may
change, and otherwise the setter stores it (#1582). Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/operand-order/ref_index.cases.json` records it.
-/

namespace MojoGrimoireTest.Parse.ReferencedIndex

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- The struct `GRI`, whose getter returns a reference to its index, and `bump`, which changes its argument. -/
private def lib : List String := [
  "struct GRI(Movable):",
  "    var a: Int",
  "    def __init__(out self): self.a = 0",
  "    def __getitem__(self, ref i: Int) -> ref [i] Int: print(\"get\", i); return i",
  "    def __setitem__(mut self, ref i: Int, v: Int): print(\"set\", i, v); self.a = v",
  "def bump(mut a: Int): a += 1; print(\"bump\", a)"]

/-- What the program with `lib` and the lines `body` prints, or that it writes to what may not change. -/
private def outcome (body : List String) : Option (List String) :=
  match parseSubset ("\n".intercalate (lib ++ body)) with
  | .ok prog => match run prog 1000000 with
    | .finished ls => some ls
    | .rejected ⟨_, .immutablePlace _⟩ => some ["immutablePlace"]
    | _ => none
  | .error _ => none

-- `k` may change: the call and `+=` change `k` itself, and no setter runs.
#guard outcome ["def h(mut gr: GRI, mut k: Int):", "    bump(gr[k])", "    gr[k] += 5", "    print(k, gr.a)", "def main():", "    var g = GRI()", "    var k = 1", "    h(g, k)"] ==
  some ["get 1", "bump 2", "get 2", "7 0"]

-- `k` may not change: the setter stores the new value, so `gr` must be one that may change.
#guard outcome ["def h(mut gr: GRI, k: Int):", "    bump(gr[k])", "    print(k, gr.a)", "def main():", "    var g = GRI()", "    h(g, 1)"] ==
  some ["get 1", "bump 2", "set 1 2", "1 2"]
#guard outcome ["def h(mut gr: GRI, k: Int):", "    gr[k] += 7", "    print(k, gr.a)", "def main():", "    var g = GRI()", "    h(g, 1)"] ==
  some ["get 1", "set 1 8", "1 8"]
#guard outcome ["def h(gr: GRI, k: Int):", "    bump(gr[k])", "    print(k)", "def main():", "    var g = GRI()", "    h(g, 1)"] ==
  some ["immutablePlace"]

end MojoGrimoireTest.Parse.ReferencedIndex
