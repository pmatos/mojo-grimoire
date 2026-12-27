import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the types of the library that own values which a call must destroy (#2051), and of
the fields of what a reference points to, whose new value is built in place (#1594). Each expected
outcome is the compiler's (the pinned nightly), as `tests/sweep/explicit-containers/ends*.cases.json` and
`tests/sweep/assigned-values/through.cases.json` record it.
-/

namespace MojoGrimoireTest.Parse.OwnedEnds

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- The declarations before `main`: `L` must be destroyed by `close`, `T` prints its moves and its
death, `H` holds a `T`, and `idh` returns a reference. -/
private def lib : List String := [
  "from std.collections import Deque, LinkedList",
  "from std.memory import ArcPointer, OwnedPointer",
  "@fieldwise_init",
  "struct L(not Deinitable):",
  "    var n: Int",
  "    def close(deinit self): print(\"close\", self.n)",
  "struct T(Movable):",
  "    var n: Int",
  "    def __init__(out self, n: Int): self.n = n; print(\"new\", n)",
  "    def __init__(out self, *, deinit move: Self): self.n = move.n; print(\"move\", self.n)",
  "    def __deinit__(deinit self): print(\"del\", self.n)",
  "struct H:",
  "    var t: T",
  "    def __init__(out self, n: Int): self.t = T(n)",
  "def idh(ref h: H) -> ref [h] H: print(\"idh\"); return h",
  "def mk(n: Int) -> T: print(\"mk\", n); return T(n)",
  "def mr(n: Int) raises -> T: print(\"mr\", n); return T(n)"]

/-- What the program with `lib` and the lines `body` prints, or whether a value is left that a call must
destroy, or a method asks for more than its elements have. -/
private def outcome (body : List String) : Option (List String) :=
  match parseSubset ("\n".intercalate (lib ++ body)) with
  | .ok prog => match run prog 1000000 with
    | .finished ls => some ls
    | .rejected ⟨_, .missingExplicitDestruction _⟩ => some ["missingExplicitDestruction"]
    | .rejected ⟨_, .violatedConstraint _ _⟩ => some ["violatedConstraint"]
    | _ => none
  | .error (.rejected ⟨_, .missingExplicitDestruction _⟩) => some ["missingExplicitDestruction"]
  | .error _ => none

-- An owner of a value that a call must destroy ends by one as well, and the last of several gives the value to it.
#guard outcome ["def main():", "    var p = ArcPointer(L(1))", "    print(p[].n)"] ==
  some ["missingExplicitDestruction"]
#guard outcome ["def main():", "    var p = ArcPointer(L(1))", "    var q = p", "    p^.deinit_with(L.close)", "    print(\"one\")", "    q^.deinit_with(L.close)"] ==
  some ["one", "close 1"]
#guard outcome ["def main():", "    var p = OwnedPointer(L(1))", "    print(p[].n)"] ==
  some ["missingExplicitDestruction"]
#guard outcome ["def main():", "    var p = OwnedPointer(L(1))", "    p^.deinit_with(L.close)"] ==
  some ["close 1"]

-- So do a linked list and a deque, also an empty one. A deque of such values takes none.
#guard outcome ["def main():", "    var d = Deque[L]()", "    print(len(d))"] ==
  some ["missingExplicitDestruction"]
#guard outcome ["def main():", "    var d = Deque[L]()", "    d.append(L(1))"] ==
  some ["violatedConstraint"]
#guard outcome ["def main():", "    var d = LinkedList[L]()", "    d.append(L(1))", "    d.append(L(2))", "    d^.deinit_with(L.close)"] ==
  some ["close 1", "close 2"]

-- A function knows only what the library asks of the elements of an open type.
#guard outcome ["def f(var d: Deque):", "    pass", "def main():", "    pass"] ==
  some ["missingExplicitDestruction"]
#guard outcome ["def f(d: Dict):", "    var a = List[d.K]()", "    print(len(a))", "def main():", "    pass"] ==
  some ["missingExplicitDestruction"]

-- A field of what a reference points to dies before the call that makes the new value, unless that may raise.
#guard outcome ["def main():", "    var h = H(20)", "    idh(h).t = mk(3)", "    print(\"end\")"] ==
  some ["new 20", "idh", "del 20", "mk 3", "new 3", "del 3", "end"]
#guard outcome ["def main():", "    var h = H(20)", "    ref r = h", "    r.t = mk(3)", "    print(\"end\")"] ==
  some ["new 20", "del 20", "mk 3", "new 3", "del 3", "end"]
#guard outcome ["def main() raises:", "    var h = H(20)", "    idh(h).t = mr(3)", "    print(\"end\")"] ==
  some ["new 20", "idh", "mr 3", "new 3", "del 20", "move 3", "del 3", "end"]

end MojoGrimoireTest.Parse.OwnedEnds
