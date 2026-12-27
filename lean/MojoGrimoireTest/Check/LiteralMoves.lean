import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what a list literal among the arguments of a call moves (#1594), of references that nothing uses, and of
loops that name their element only where the program never gets (#1592). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/argument-order/moved_*.cases.json`,
`tests/sweep/transfers/unkept.cases.json` and `tests/sweep/iterator-deaths/unreached.cases.json` record it.
-/

namespace MojoGrimoireTest.Check.LiteralMoves

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- The declarations before `main`. -/
private def lib : List String := [
  "struct T(ImplicitlyCopyable):",
  "    var n: Int",
  "    def __init__(out self, n: Int): self.n = n",
  "    def __deinit__(deinit self): print(\"del\", self.n)",
  "    def g(var self, q: List[T]): print(len(q))",
  "def two(q: List[T], r: T): print(len(q), r.n)",
  "def both(q: List[T], r: List[T]): print(len(q), len(r))",
  "def num(n: Int, q: List[T]): print(n, len(q))",
  "def taken(var r: T, q: List[T]): print(r.n, len(q))",
  "def read(t: T) -> Int: print(\"read\"); return t.n",
  "def up(ref x: Int) -> ref[x] Int: print(\"up\", x); return x"]

/-- What the program with `lib` and the `body` of `main` prints, or the class of its error. -/
private def outcome (body : List String) : Option (List String) :=
  match parseSubset ("\n".intercalate (lib ++ ["def main():"] ++ body.map ("    " ++ ·))) with
  | .ok prog => match run prog 1000000 with
    | .finished ls => some ls
    | .rejected ⟨_, .uninitializedUse _⟩ => some ["uninitializedUse"]
    | .rejected ⟨_, .argumentExclusivity _⟩ => some ["argumentExclusivity"]
    | .rejected ⟨_, .immutablePlace _⟩ => some ["immutablePlace"]
    | _ => none
  | .error _ => none

-- A call reads its places once the literals among its arguments are built.
#guard outcome ["var b = T(1)", "two([b^], b)"] == some ["uninitializedUse"]
#guard outcome ["var b = T(1)", "num(b.n, [b^])"] == some ["uninitializedUse"]
#guard outcome ["var b = T(1)", "b^.g([b^])"] == some ["uninitializedUse"]
#guard outcome ["var b = T(1)", "taken(b^, [b^])"] == some ["uninitializedUse"]
#guard outcome ["var b = T(1)", "both([b^], [b])"] == some ["uninitializedUse"]

-- What an argument calls comes before, and so does a copy for an earlier parameter.
#guard outcome ["var b = T(1)", "num(read(b), [b^])"] == some ["read", "1 1", "del 1"]
#guard outcome ["var b = T(1)", "both([b], [b^])"] == some ["1 1", "del 1", "del 1"]
#guard outcome ["var b = T(1)", "taken(b, [b^])"] == some ["1 1", "del 1", "del 1"]

-- One literal moves a place once.
#guard outcome ["var b = T(1)", "var x: List[T] = [b^, b^]"] == some ["argumentExclusivity"]

-- A reference into a value that only its own line makes is not used, and the value dies there.
#guard outcome ["var n = 4", "up(n[0])", "print(\"end\")"] == some ["up 4", "end"]
#guard outcome ["up(T(3).n)", "print(\"end\")"] == some ["up 3", "del 3", "end"]

-- A list that the loop only counts dies before it, also when a part that never runs names the element.
#guard outcome ["var xs: List[T] = [T(1)]", "for p in xs:", "    if False: print(p.n)", "    print(\"body\")"] ==
  some ["del 1", "body"]
#guard outcome ["var xs: List[T] = [T(1)]", "for p in xs:", "    if p.n > 0: print(p.n)", "    print(\"body\")"] ==
  some ["1", "body", "del 1"]
#guard outcome ["var xs: List[T] = [T(1)]", "for p in xs:", "    if False: p.n = 3", "    print(\"body\")"] ==
  some ["immutablePlace"]

end MojoGrimoireTest.Check.LiteralMoves
